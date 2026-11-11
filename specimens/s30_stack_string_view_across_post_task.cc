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
#include <string>
#include <string_view>
#include <utility>

#include "base/check.h"
#include "base/functional/bind.h"
#include "base/functional/callback.h"
#include "base/memory/weak_ptr.h"
#include "base/run_loop.h"
#include "base/task/bind_post_task.h"
#include "base/task/single_thread_task_executor.h"
#include "base/threading/thread.h"

namespace {

constexpr std::string_view kExpectedPrefix =
    "Operation failed with long heap-allocated payload: ";

struct Producer {
  using ErrorCB = base::OnceCallback<void(std::string_view)>;
  explicit Producer(ErrorCB cb) : cb_(std::move(cb)) {}

  void OnError(const std::string& msg) {
    std::string local = std::string(kExpectedPrefix) + msg;
    std::move(cb_).Run(local);
    local.assign(local.size(), 'X');
  }

  ErrorCB cb_;
};

struct H {
  void Start(base::OnceClosure quit) {
    quit_ = std::move(quit);
    c_ = std::make_unique<Producer>(base::BindPostTaskToCurrentDefault(
        base::BindOnce(&H::Report, weak_factory_.GetWeakPtr())));
  }

  void Report(std::string_view s) {
    CHECK(s.starts_with(kExpectedPrefix));
    std::move(quit_).Run();
  }

  base::OnceClosure quit_;
  std::unique_ptr<Producer> c_;
  base::WeakPtrFactory<H> weak_factory_{this};
};

}  // namespace

int main() {
  base::SingleThreadTaskExecutor main_executor;
  base::RunLoop loop;

  H h;
  h.Start(loop.QuitClosure());

  base::Thread worker_thread("worker");
  worker_thread.Start();
  worker_thread.task_runner()->PostTask(
      FROM_HERE, base::BindOnce(&Producer::OnError,
                                base::Unretained(h.c_.get()), "busy"));

  loop.Run();
  worker_thread.Stop();
  return 0;
}
