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

#include <map>
#include <memory>

#include "base/check.h"
#include "base/functional/bind.h"
#include "base/memory/ref_counted.h"
#include "base/memory/scoped_refptr.h"
#include "base/no_destructor.h"
#include "base/synchronization/lock.h"
#include "base/thread_annotations.h"
#include "base/threading/platform_thread.h"
#include "base/threading/thread.h"
#include "base/time/time.h"

namespace {

struct E : base::RefCountedThreadSafe<E> {
  explicit E(int k) : guid_(std::make_unique<int>(k)) {}
  int guid() const { return *guid_; }
  std::unique_ptr<int> guid_;

 private:
  friend class base::RefCountedThreadSafe<E>;
  ~E() = default;
};

struct R {
  static R* Get() {
    static base::NoDestructor<R> instance;
    return instance.get();
  }

  void Insert(int k, scoped_refptr<const E> e) {
    base::AutoLock l(lock_);
    m_[k] = std::move(e);
  }

  const E* Lookup(int k) const {
    base::AutoLock l(lock_);
    auto it = m_.find(k);
    return it != m_.end() ? it->second.get() : nullptr;
  }

  void Remove(int k) {
    base::AutoLock l(lock_);
    m_.erase(k);
  }

  mutable base::Lock lock_;
  std::map<int, scoped_refptr<const E>> m_ GUARDED_BY(lock_);
};

void OnWorkerThread(int k) {
  if (const E* e = R::Get()->Lookup(k)) {
    base::PlatformThread::Sleep(base::Microseconds(30));
    CHECK_EQ(e->guid(), k);
  }
}

}  // namespace

int main() {
  base::Thread worker("worker");
  worker.Start();

  for (int i = 0; i < 1000; ++i) {
    R::Get()->Insert(1, base::MakeRefCounted<const E>(1));
    worker.task_runner()->PostTask(FROM_HERE,
                                   base::BindOnce(&OnWorkerThread, 1));
    base::PlatformThread::Sleep(base::Microseconds(10));
    R::Get()->Remove(1);
  }

  worker.Stop();
  return 0;
}
