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
#include "base/memory/ref_counted.h"
#include "base/memory/scoped_refptr.h"
#include "base/task/sequenced_task_runner.h"
#include "base/threading/thread.h"

namespace {

struct SimpleWatcher {
  explicit SimpleWatcher(scoped_refptr<base::SequencedTaskRunner> runner)
      : runner_(std::move(runner)) {}

  void Watch(base::RepeatingClosure cb) {
    runner_->PostTask(FROM_HERE, std::move(cb));
  }

  scoped_refptr<base::SequencedTaskRunner> runner_;
};

struct P : base::RefCountedThreadSafe<P> {
  explicit P(scoped_refptr<base::SequencedTaskRunner> runner)
      : watcher_(std::make_unique<SimpleWatcher>(std::move(runner))) {}

  void Start() {
    watcher_->Watch(
        base::BindRepeating(&P::OnReadable, base::Unretained(this)));
  }

  void OnReadable() { CHECK_EQ(*pipe_, 1); }

  std::unique_ptr<SimpleWatcher> watcher_;
  std::unique_ptr<int> pipe_ = std::make_unique<int>(1);

 private:
  friend class base::RefCountedThreadSafe<P>;
  ~P() = default;
};

}  // namespace

int main() {
  base::Thread bg("worker");
  bg.Start();

  {
    auto p = base::MakeRefCounted<P>(bg.task_runner());
    p->Start();
  }

  bg.Stop();
  return 0;
}
