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

#include <cmath>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <memory>
#include <vector>

#include "base/check.h"
#include "base/check_op.h"
#include "base/synchronization/lock.h"
#include "base/thread_annotations.h"

namespace oxidizable_testdata {

int AcceptCheckOpMacrosAndUserLambda(int a, int b) {
  CHECK_LT(a, b);
  CHECK_EQ(a + (b - a), b);
  DCHECK_GE(b, a);
  DCHECK([&]() { return a < b; }());
  return b - a;
}

int RejectBorrowInvalidatedBeforeCheckOp() {
  std::vector<int> v = {1, 2};
  const int& r = v[0];
  v.clear();
  CHECK_EQ(r, 1);
  return 0;
}

int32_t AcceptMixedWidthCompoundAssignments(int32_t base,
                                            size_t step,
                                            uint32_t mod,
                                            int mask) {
  bool any = false;
  any |= (mask & 1);
  any &= (mask != 0);
  int32_t acc = base;
  acc += step;
  acc -= step / 2;
  acc %= mod;
  acc <<= (step & 3);
  uint8_t flags = 1;
  flags |= mask;
  return any ? acc + static_cast<int32_t>(flags) : 0;
}

class OutcomeBox {
 public:
  bool IsReady() const { return code_ == 0; }
  explicit operator bool() const { return IsReady() && value_ > 0; }
  int ValueOrZero() const { return static_cast<bool>(*this) ? value_ : 0; }

 private:
  int code_ = 0;
  int value_ = 1;
};

int64_t AcceptTypedMathBuiltins(int32_t a, int64_t b, float f, double d) {
  int32_t abs_a = std::abs(a);
  int64_t abs_b = std::abs(b);
  float round_f = std::round(f);
  double abs_d = std::abs(d);
  return static_cast<int64_t>(abs_a) + abs_b +
         static_cast<int64_t>(round_f + abs_d);
}

enum class Stage {
  kInit,
  kDone,
};

int64_t ConsumeScalarAndEnumRefs(const double& d,
                                 bool& flipped,
                                 const Stage& stage) {
  flipped = (stage == Stage::kDone);
  return static_cast<int64_t>(d);
}

int64_t ForwardScalarAndEnumRefs(const double& d,
                                 bool& flipped,
                                 const Stage& stage) {
  return ConsumeScalarAndEnumRefs(d, flipped, stage);
}

class WidgetBase {
 public:
  int BaseId() const { return id_; }
  void BumpBase() { id_ += 1; }

 private:
  int id_ = 0;
};

int ReadWidgetRef(const WidgetBase& w) {
  return w.BaseId();
}

class SpecialWidget : public WidgetBase {
 public:
  int AcceptUpcastReceiverAndArg() {
    BumpBase();
    return ReadWidgetRef(*this) + BaseId();
  }

  const WidgetBase* AcceptReturnUpcastPtr() const { return SelfPtr(); }

  WidgetBase* RejectConstDerivedPtrIntoMutBasePtr() {
    WidgetBase* base = ChildMut();
    return base;
  }

  const void* AcceptDataAsVoidPtr() const { return bytes_; }

 private:
  const SpecialWidget* SelfPtr() const { return this; }
  SpecialWidget* ChildMut() const { return child_.get(); }
  std::unique_ptr<SpecialWidget> child_;
  const uint8_t* bytes_ = nullptr;
};

struct SlotItem {
  int v = 0;
};

void MutateTwoItems(SlotItem* first, SlotItem* second);

class DualOwner {
 public:
  void RejectConstMethodMutatingTwoOwnedItems() const {
    MutateTwoItems(first_.get(), second_.get());
  }

 private:
  std::unique_ptr<SlotItem> first_;
  std::unique_ptr<SlotItem> second_;
};

#define OXID_NOOP_LITERAL 0
#define OXID_REPEAT_THREE(idx) for (int idx = 0; idx < 3; ++idx)

int AcceptMacroForAndDiscardedLiteral() {
  OXID_NOOP_LITERAL;
  int total = 0;
  OXID_REPEAT_THREE(i) {
    total += i;
  }
  return total;
}

#undef OXID_REPEAT_THREE
#undef OXID_NOOP_LITERAL

int AcceptStmtExprAndGotoControlFlow(int x, int mode) {
  int checked = ({
    if (x < -100) {
      return -1;
    }
    x + 1;
  });
  int total = ({
    int doubled = checked * 2;
    doubled + 1;
  });
  int tries = 0;
retry:
  if (total < 0) {
    goto cleanup;
  }
  switch (mode) {
    case 0:
      total += 1;
      break;
    case 1:
      total += 2;
      break;
    default:
      goto cleanup;
  }
  if (tries == 0 && x > 10) {
    tries += 1;
    goto retry;
  }
cleanup:
  return total;
}

void ConsumeUniqueInt(std::unique_ptr<int> p);

void RejectBackwardGotoLoopUseAfterMove(std::unique_ptr<int> p, int limit) {
  int step = 0;
retry:
  ConsumeUniqueInt(std::move(p));
  if (step < limit) {
    step += 1;
    goto retry;
  }
}

#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wsometimes-uninitialized"
int RejectGotoBypassingVarInit(bool skip) {
  if (skip) {
    goto done;
  }
  int computed;
  computed = 7;
done:
  return computed;
}
#pragma clang diagnostic pop

const int* RejectStmtExprDanglingLocalAddr() {
  return ({
    int local_val = 42;
    &local_val;
  });
}

int AcceptLocalStaticFromParam(int seed) {
  static const int kCachedOffset = seed + 4;
  return seed + kCachedOffset;
}

int RejectLocalStaticRawPtr(int* raw) {
  static int* const kSharedRaw = raw;
  return kSharedRaw ? *kSharedRaw : 0;
}

template <typename T>
struct SpecConverter {
  static int Convert(T v) { return static_cast<int>(v); }
};

template <>
struct SpecConverter<bool> {
  static int Convert(bool v) { return v ? 10 : 20; }
};

int AcceptSpecializedTemplateCall(int a, bool b) {
  return SpecConverter<int>::Convert(a) + SpecConverter<bool>::Convert(b);
}

class GuardedCounterHolder {
 public:
  int AcceptAutoLockRead() const {
    base::AutoLock auto_lock(lock_);
    return counter_;
  }

  int RejectUnlockedGuardedRead() const NO_THREAD_SAFETY_ANALYSIS {
    return counter_;
  }

 private:
  mutable base::Lock lock_;
  int counter_ GUARDED_BY(lock_) = 0;
};

struct EnvelopeWithAnonPayload {
  int tag = 0;
  union {
    int code;
    uint32_t bits;
  };
};

int AcceptArrayParamAndAnonUnion(const uint8_t key[16],
                                 const EnvelopeWithAnonPayload& env) {
  const uint8_t* ptr = key;
  _Atomic(int) seq = env.code;
  return (ptr ? static_cast<int>(ptr[0]) : 0) + seq;
}

}  // namespace oxidizable_testdata
