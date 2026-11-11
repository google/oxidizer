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
#include "base/synchronization/lock.h"
#include "base/thread_annotations.h"
#include "base/threading/thread.h"

namespace {

struct I : base::RefCounted<I> {
  void Use() const { CHECK_EQ(*buf_, 1); }
  std::unique_ptr<int> buf_ = std::make_unique<int>(1);

 private:
  friend class base::RefCounted<I>;
  ~I() = default;
};

struct B {
  scoped_refptr<I> Get() {
    base::AutoLock l(lock_);
    if (!i_) {
      i_ = base::MakeRefCounted<I>();
    }
    return i_;
  }

  base::Lock lock_;
  scoped_refptr<I> i_ GUARDED_BY(lock_);
};

}  // namespace

int main() {
  B b;
  base::Thread drdc("worker");
  drdc.Start();

  for (int i = 0; i < 20000; ++i) {
    scoped_refptr<I> local = b.Get();
    drdc.task_runner()->PostTask(
        FROM_HERE,
        base::BindOnce([](scoped_refptr<I> img) { img->Use(); }, local));
  }

  drdc.Stop();
  return 0;
}
