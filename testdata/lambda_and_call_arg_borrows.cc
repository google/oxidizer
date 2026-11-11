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
#include <vector>

#include "base/functional/bind.h"
#include "base/functional/callback.h"
#include "base/synchronization/lock.h"
#include "base/thread_annotations.h"

namespace oxidizable_testdata {

int RejectLambdaInternalInvalidation() {
  std::vector<int> v = {1, 2, 3};
  auto f = [&]() {
    int& r = v[0];
    v.clear();
    return r;
  };
  return f();
}

int RejectLambdaCaptureBorrowAcrossClear() {
  std::vector<int> v = {1, 2, 3};
  auto f = [&]() { return v[0]; };
  v.clear();
  return f();
}

int AcceptLambdaCaptureBorrowBeforeClear() {
  std::vector<int> v = {1, 2, 3};
  auto f = [&]() { return v[0]; };
  int x = f();
  v.clear();
  return x;
}

int RejectLambdaInitCaptureUseAfterMove() {
  auto p = std::make_unique<int>(42);
  auto f = [q = std::move(p)]() mutable {
    auto taken = std::move(q);
    return *q + *taken;
  };
  return f();
}

class LockedBox {
 public:
  static base::OnceClosure RejectUnlockedAsyncLambda(
      std::unique_ptr<LockedBox> box) {
    base::AutoLock caller_lock(box->lock_);
    box->count_ += 1;
    return base::BindOnce(
        [](std::unique_ptr<LockedBox> self)
            NO_THREAD_SAFETY_ANALYSIS { self->count_ += 1; },
        std::move(box));
  }

  static base::OnceClosure AcceptSelfLockingAsyncLambda(
      std::unique_ptr<LockedBox> box) {
    return base::BindOnce(
        [](std::unique_ptr<LockedBox> self) {
          base::AutoLock auto_lock(self->lock_);
          self->count_ += 1;
        },
        std::move(box));
  }

  int AcceptIileUnderCallerLock(int delta) {
    base::AutoLock auto_lock(lock_);
    return ([&]() EXCLUSIVE_LOCKS_REQUIRED(lock_) { return delta + count_; })();
  }

 private:
  base::Lock lock_;
  int count_ GUARDED_BY(lock_) = 0;
};

class ReceiverArgOrder {
 public:
  struct Sink {
    virtual ~Sink() = default;
    virtual void OnValue(int v) = 0;
  };

  void SetScalar(int x) { val_ = x; }
  void SetFromRef(const int& x) { val_ = x; }
  int ReadScalar() const { return val_ + 1; }
  const int& ReadRef() const { return val_; }

  void AcceptMutateWithFieldScalar() { SetScalar(val_); }

  void AcceptMutateWithConstGetterScalar() { SetScalar(ReadScalar()); }

  void AcceptExternalCallWithConstGetterScalar(Sink* sink) {
    if (sink) {
      sink->OnValue(ReadScalar());
    }
    val_ += 1;
  }

  void RejectMutateWithConstGetterRef() { SetFromRef(ReadRef()); }

  void WriteLocalOutAndOptionalSink(int* out_a, int* out_b, Sink* maybe_sink) {
    *out_a = val_;
    *out_b = val_ + 1;
    val_ += 1;
    if (maybe_sink) {
      maybe_sink->OnValue(val_);
    }
  }

  int AcceptMutateWithLocalOutAndNullptr() {
    int a = 0;
    int b = 0;
    WriteLocalOutAndOptionalSink(&a, &b, nullptr);
    return a + b;
  }

 private:
  int val_ = 0;
};

}  // namespace oxidizable_testdata
