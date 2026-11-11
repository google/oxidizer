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
#include "base/memory/raw_ptr.h"
#include "base/memory/ref_counted.h"
#include "base/memory/scoped_refptr.h"
#include "base/synchronization/lock.h"
#include "base/thread_annotations.h"
#include "base/threading/thread.h"

namespace {

struct Consumer {
  void Consume() { CHECK_EQ(*fifo_, 1); }
  std::unique_ptr<int> fifo_ = std::make_unique<int>(1);
};

struct Source {
  explicit Source(std::unique_ptr<Consumer> c) : c_(std::move(c)) {}
  std::unique_ptr<Consumer> c_;
};

struct H : base::RefCountedThreadSafe<H> {
  explicit H(Consumer* c) : c_(c) {}

  void Process() {
    base::AutoTryLock l(lock_);
    if (l.is_acquired() && c_) {
      c_->Consume();
    }
  }

  base::Lock lock_;
  raw_ptr<Consumer, DisableDanglingPtrDetection> c_ GUARDED_BY(lock_);

 private:
  friend class base::RefCountedThreadSafe<H>;
  ~H() = default;
};

struct Node {
  void Init() {
    auto c = std::make_unique<Consumer>();
    h_ = base::MakeRefCounted<H>(c.get());
    src_ = std::make_unique<Source>(std::move(c));
  }

  std::unique_ptr<Source> src_;
  scoped_refptr<H> h_;
};

}  // namespace

int main() {
  Node node;
  node.Init();

  base::Thread worker_thread("worker");
  worker_thread.Start();

  node.src_.reset();
  worker_thread.task_runner()->PostTask(FROM_HERE,
                                       base::BindOnce(&H::Process, node.h_));

  worker_thread.Stop();
  return 0;
}
