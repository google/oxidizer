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
#include "base/memory/raw_ptr.h"
#include "base/memory/ref_counted.h"
#include "base/memory/scoped_refptr.h"
#include "base/synchronization/lock.h"
#include "base/thread_annotations.h"
#include "base/threading/platform_thread.h"
#include "base/threading/thread.h"
#include "base/time/time.h"

namespace {

struct Part {
  void Use() { CHECK_EQ(*alive_, 99); }
  std::unique_ptr<int> alive_ = std::make_unique<int>(99);
};

struct F {
  Part* GetPart() { return &sf_; }
  Part sf_;
};

struct Ref : base::RefCountedThreadSafe<Ref> {
  void SetOnMainThread(F* f) {
    base::AutoLock l(lock_);
    f_ = f;
  }

  template <typename Fn>
  void Execute(Fn fn) {
    base::AutoLock l(lock_);
    if (f_) {
      fn(f_);
    }
  }

  base::Lock lock_;
  raw_ptr<F> f_ GUARDED_BY(lock_) = nullptr;

 private:
  friend class base::RefCountedThreadSafe<Ref>;
  ~Ref() = default;
};

void AllocateOnWorker(scoped_refptr<Ref> ref) {
  Part* sf = nullptr;
  ref->Execute([&](F* f) { sf = f->GetPart(); });
  if (sf) {
    base::PlatformThread::Sleep(base::Microseconds(40));
    sf->Use();
  }
}

}  // namespace

int main() {
  auto ref = base::MakeRefCounted<Ref>();
  base::Thread drdc("worker");
  drdc.Start();

  for (int i = 0; i < 1000; ++i) {
    auto f = std::make_unique<F>();
    ref->SetOnMainThread(f.get());
    drdc.task_runner()->PostTask(FROM_HERE,
                                 base::BindOnce(&AllocateOnWorker, ref));
    base::PlatformThread::Sleep(base::Microseconds(10));
    ref->SetOnMainThread(nullptr);
  }

  drdc.Stop();
  return 0;
}
