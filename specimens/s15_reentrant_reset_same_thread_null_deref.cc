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

#include "base/check.h"
#include "base/functional/bind.h"
#include "base/memory/scoped_refptr.h"
#include "base/synchronization/lock.h"
#include "base/task/single_thread_task_runner.h"
#include "base/thread_annotations.h"
#include "base/threading/thread.h"

namespace {

struct Scope {
  void Use() { CHECK_EQ(*agent_, 1); }
  std::unique_ptr<int> agent_ = std::make_unique<int>(1);
};

struct W {
  void Terminate() {
    {
      base::AutoLock l(lock_);
      terminate_ = true;
    }
    runner_->PostTask(
        FROM_HERE, base::BindOnce(&W::Shutdown, base::Unretained(this)));
  }

  void RunTaskWithNestedChildExit() {
    OnChildExited();
    DidProcessTask();
  }

  void OnChildExited() {
    base::AutoLock l(lock_);
    if (terminate_) {
      Shutdown();
    }
  }

  void Shutdown() { scope_.reset(); }

  void DidProcessTask() { scope_->Use(); }

  base::Lock lock_;
  bool terminate_ GUARDED_BY(lock_) = false;
  std::unique_ptr<Scope> scope_ = std::make_unique<Scope>();
  scoped_refptr<base::SingleThreadTaskRunner> runner_;
};

}  // namespace

int main() {
  base::Thread worker("worker");
  worker.Start();

  W w;
  w.runner_ = worker.task_runner();
  w.Terminate();
  worker.task_runner()->PostTask(
      FROM_HERE,
      base::BindOnce(&W::RunTaskWithNestedChildExit, base::Unretained(&w)));

  worker.Stop();
  return 0;
}
