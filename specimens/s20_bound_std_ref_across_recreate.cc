// Copyright 2026 Google LLC
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

#include <functional>
#include <memory>
#include <utility>

#include "base/check.h"
#include "base/functional/bind.h"
#include "base/functional/callback.h"
#include "base/memory/scoped_refptr.h"
#include "base/run_loop.h"
#include "base/task/sequenced_task_runner.h"
#include "base/task/single_thread_task_executor.h"
#include "base/threading/thread.h"

namespace {

struct Processor {
  explicit Processor(scoped_refptr<base::SequencedTaskRunner> main_runner)
      : main_runner_(std::move(main_runner)) {}

  void Flush(base::OnceClosure done) {
    main_runner_->PostTask(FROM_HERE, std::move(done));
  }

  void Reconfigure() { CHECK_EQ(*state_, 1); }

  scoped_refptr<base::SequencedTaskRunner> main_runner_;
  std::unique_ptr<int> state_ = std::make_unique<int>(1);
};

void FlushProcessor(Processor& e, base::OnceClosure done) {
  e.Flush(std::move(done));
}

void UseProcessor(Processor& e) {
  e.Reconfigure();
}

struct W {
  explicit W(scoped_refptr<base::SequencedTaskRunner> worker_runner)
      : video_runner_(std::move(worker_runner)),
        e_(new Processor(base::SequencedTaskRunner::GetCurrentDefault()),
           base::OnTaskRunnerDeleter(video_runner_)) {}

  void Update(base::OnceClosure quit) {
    auto done = base::BindOnce(&UseProcessor, std::ref(*e_)).Then(std::move(quit));
    video_runner_->PostTask(
        FROM_HERE,
        base::BindOnce(&FlushProcessor, std::ref(*e_), std::move(done)));
  }

  void Recreate() {
    e_.reset(new Processor(base::SequencedTaskRunner::GetCurrentDefault()));
  }

  scoped_refptr<base::SequencedTaskRunner> video_runner_;
  std::unique_ptr<Processor, base::OnTaskRunnerDeleter> e_;
};

}  // namespace

int main() {
  base::SingleThreadTaskExecutor main_executor;
  base::Thread worker_thread("worker");
  worker_thread.Start();

  W w(worker_thread.task_runner());
  base::RunLoop loop;
  w.Update(loop.QuitClosure());
  w.Recreate();
  loop.Run();

  worker_thread.Stop();
  return 0;
}
