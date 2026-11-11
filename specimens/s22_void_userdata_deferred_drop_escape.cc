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

#include <memory>
#include <utility>

#include "base/check.h"
#include "base/functional/bind.h"
#include "base/functional/callback_helpers.h"
#include "base/memory/raw_ptr.h"
#include "base/memory/scoped_refptr.h"
#include "base/run_loop.h"
#include "base/task/sequenced_task_runner.h"
#include "base/task/single_thread_task_executor.h"
#include "base/threading/platform_thread.h"
#include "base/threading/thread.h"
#include "base/time/time.h"

namespace {

struct W;

struct H {
  ~H() = default;
  raw_ptr<W> w_ = nullptr;
  std::unique_ptr<int> stream_ = std::make_unique<int>(1);
};

struct W {
  explicit W(scoped_refptr<base::SequencedTaskRunner> runner)
      : runner_(std::move(runner)) {
    h_->w_ = this;
  }

  ~W() {
    h_->w_ = nullptr;
    runner_->PostDelayedTask(FROM_HERE,
                             base::DoNothingWithBoundArgs(std::move(h_)),
                             base::Milliseconds(1));
  }

  void Render() {}

  std::unique_ptr<H> h_ = std::make_unique<H>();
  scoped_refptr<base::SequencedTaskRunner> runner_;
};

void OnTick(void* user_data) {
  H* h = static_cast<H*>(user_data);
  base::PlatformThread::Sleep(base::Milliseconds(5));
  CHECK_EQ(*h->stream_, 1);
  if (h->w_) {
    h->w_->Render();
  }
}

}  // namespace

int main() {
  base::SingleThreadTaskExecutor main_executor;
  base::Thread worker("worker");
  worker.Start();

  void* user_data = nullptr;
  {
    W w(base::SequencedTaskRunner::GetCurrentDefault());
    user_data = w.h_.get();
    worker.task_runner()->PostTask(FROM_HERE,
                                     base::BindOnce(&OnTick, user_data));
  }

  base::RunLoop loop;
  base::SequencedTaskRunner::GetCurrentDefault()->PostDelayedTask(
      FROM_HERE, loop.QuitClosure(), base::Milliseconds(10));
  loop.Run();

  worker.Stop();
  return 0;
}
