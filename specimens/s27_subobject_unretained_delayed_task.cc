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
#include "base/functional/callback.h"
#include "base/memory/scoped_refptr.h"
#include "base/run_loop.h"
#include "base/task/single_thread_task_executor.h"
#include "base/task/single_thread_task_runner.h"
#include "base/time/time.h"

namespace {

struct W {
  struct Sub {
    void Reject() { CHECK_EQ(*resolver_, 1); }
    std::unique_ptr<int> resolver_ = std::make_unique<int>(1);
  };

  explicit W(scoped_refptr<base::SingleThreadTaskRunner> runner)
      : runner_(std::move(runner)) {}

  void Schedule(base::OnceClosure quit) {
    runner_->PostDelayedTask(
        FROM_HERE,
        base::BindOnce(&W::OnTimeout, base::Unretained(&sub_), std::move(quit)),
        base::Milliseconds(1));
  }

  static void OnTimeout(Sub* s, base::OnceClosure quit) {
    s->Reject();
    std::move(quit).Run();
  }

  Sub sub_;
  scoped_refptr<base::SingleThreadTaskRunner> runner_;
};

}  // namespace

int main() {
  base::SingleThreadTaskExecutor executor;
  base::RunLoop loop;

  {
    auto w = std::make_unique<W>(
        base::SingleThreadTaskRunner::GetCurrentDefault());
    w->Schedule(loop.QuitClosure());
  }

  loop.Run();
  return 0;
}
