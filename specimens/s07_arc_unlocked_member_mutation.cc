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

#include "base/functional/bind.h"
#include "base/functional/callback_helpers.h"
#include "base/memory/ref_counted.h"
#include "base/memory/scoped_refptr.h"
#include "base/task/single_thread_task_runner.h"
#include "base/threading/thread.h"

namespace {

struct S : base::RefCountedThreadSafe<S> {
  void Connect() {
    runner_->PostTask(
        FROM_HERE, base::BindOnce(&S::DoConnect, base::WrapRefCounted(this)));
  }

  void DoConnect() {
    t_ = std::make_unique<base::Thread>("Recv");
    t_->Start();
  }

  void Receive() {
    if (!t_) {
      return;
    }
    t_->task_runner()->PostTask(FROM_HERE, base::DoNothing());
  }

  void Disconnect() {
    if (t_) {
      t_->Stop();
      t_.reset();
    }
  }

  scoped_refptr<base::SingleThreadTaskRunner> runner_;
  std::unique_ptr<base::Thread> t_;

 private:
  friend class base::RefCountedThreadSafe<S>;
  ~S() = default;
};

}  // namespace

int main() {
  base::Thread worker_thread("worker");
  worker_thread.Start();

  auto s = base::MakeRefCounted<S>();
  s->runner_ = worker_thread.task_runner();

  for (int i = 0; i < 2000; ++i) {
    s->Connect();
    s->Receive();
    s->Disconnect();
  }

  worker_thread.Stop();
  return 0;
}
