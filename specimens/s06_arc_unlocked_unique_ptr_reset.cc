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
#include "base/memory/ref_counted.h"
#include "base/memory/scoped_refptr.h"
#include "base/task/sequenced_task_runner.h"
#include "base/threading/platform_thread.h"
#include "base/threading/thread.h"
#include "base/time/time.h"

namespace {

struct Host {
  void OnStep() { CHECK_EQ(*valid_, 7); }
  std::unique_ptr<int> valid_ = std::make_unique<int>(7);
};

struct M : base::RefCountedThreadSafe<M> {
  void SetHost(std::unique_ptr<Host> h) {
    h_ = std::move(h);
    runner_->PostTask(
        FROM_HERE, base::BindOnce(&M::OnDisconnected, base::WrapRefCounted(this)));
  }

  void OnDisconnected() { h_.reset(); }

  void OnStep() {
    if (Host* h = h_ ? h_.get() : nullptr) {
      base::PlatformThread::Sleep(base::Microseconds(30));
      h->OnStep();
    }
  }

  std::unique_ptr<Host> h_;
  scoped_refptr<base::SequencedTaskRunner> runner_;

 private:
  friend class base::RefCountedThreadSafe<M>;
  ~M() = default;
};

}  // namespace

int main() {
  base::Thread worker("worker");
  worker.Start();

  auto m = base::MakeRefCounted<M>();
  m->runner_ = worker.task_runner();

  for (int i = 0; i < 1000; ++i) {
    m->SetHost(std::make_unique<Host>());
    m->OnStep();
  }

  worker.Stop();
  return 0;
}
