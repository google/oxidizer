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

#include <atomic>
#include <bitset>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <utility>
#include <vector>

#include "base/atomic_sequence_num.h"
#include "base/check.h"
#include "base/feature_list.h"
#include "base/memory/ref_counted.h"
#include "base/memory/scoped_refptr.h"
#include "base/memory/weak_ptr.h"
#include "base/no_destructor.h"

namespace oxidizable_testdata {

void ConsumeOwnedInt(std::unique_ptr<int> p);
bool ObserveFeature(const base::Feature& feature);

int AcceptSwitchContainingCheckInArm(int tag, int x) {
  switch (tag) {
    case 1:
      CHECK(x > 0);
      return x + 1;
    default:
      return 0;
  }
}

int RejectUseAfterMoveInsideSwitchWithCheck(int tag,
                                            std::unique_ptr<int> ptr) {
  switch (tag) {
    case 1:
      DCHECK(ptr != nullptr);
      ConsumeOwnedInt(std::move(ptr));
      return *ptr;
    default:
      return 0;
  }
}

template <typename T>
const T& FirstOrFallback(const std::vector<T>& items [[clang::lifetimebound]],
                         const T& fallback [[clang::lifetimebound]]) {
  return items.empty() ? fallback : items[0];
}

int AcceptTemplateBorrowBeforeClear() {
  std::vector<int> items = {4, 5};
  int fallback = 0;
  int copy = FirstOrFallback(items, fallback);
  items.clear();
  return copy;
}

int RejectTemplateBorrowHeldAcrossClear() {
  std::vector<int> items = {4, 5};
  int fallback = 0;
  const int& ref = FirstOrFallback(items, fallback);
  items.clear();
  return ref;
}

template <typename T>
int BadTemplateUseAfterMove(std::unique_ptr<T> p) {
  std::unique_ptr<T> moved = std::move(p);
  return moved ? *p : 0;
}

int ExerciseBadTemplateInstantiation(std::unique_ptr<int> p) {
  return BadTemplateUseAfterMove(std::move(p));
}

template <typename T>
class LocalHolder {
 public:
  explicit LocalHolder(T v) : value_(v) {}
  T Get() const { return value_; }
  void Set(T v) { value_ = v; }

 private:
  T value_;
};

int AcceptClassTemplateMethodCalls(int x) {
  LocalHolder<int> holder(x);
  holder.Set(x + 2);
  return holder.Get();
}

static base::AtomicSequenceNumber g_test_seq;
constexpr int* kNullIntPtr = nullptr;
const void* const kSentinelUserDataKey = &kSentinelUserDataKey;
static std::atomic<uint8_t> g_category_state{0};

struct CategoryRegistry {
  std::atomic<uint8_t>* const state;
};
constexpr CategoryRegistry kCategoryRegistry{&g_category_state};

union ScalarPayload {
  int code;
  float ratio;
};

struct IconRep {
  ScalarPayload payload;
};
constexpr IconRep kIconRep{{7}};

BASE_FEATURE(kTestSampleFeature,
             "TestSampleFeature",
             base::FEATURE_ENABLED_BY_DEFAULT);

int AcceptReadOnlyNoDestructorVector(size_t idx) {
  static const base::NoDestructor<std::vector<int>> kValues({10, 20, 30});
  return idx < kValues->size() ? (*kValues)[idx] : 0;
}

int AcceptAtomicSequenceNumberStatic() {
  return g_test_seq.GetNext();
}

bool AcceptConstexprNullptrGlobal(const int* p) {
  return p == kNullIntPtr;
}

bool AcceptSelfReferentialUserDataKey(const void* candidate) {
  return candidate == kSentinelUserDataKey;
}

uint8_t AcceptConstexprAtomicPtrRegistry() {
  return kCategoryRegistry.state->load(std::memory_order_relaxed);
}

bool AcceptConstexprScalarUnionAndBitset(size_t bit) {
  static constexpr std::bitset<8> kMask(0x5u);
  return bit < 8 && kMask.test(bit) && kIconRep.payload.code > 0;
}

bool AcceptBaseFeatureStatic() {
  return ObserveFeature(kTestSampleFeature);
}

std::vector<int>* RejectEscapeMutPtrFromNoDestructor() {
  static base::NoDestructor<std::vector<int>> values({1, 2});
  return values.get();
}

struct SlotNode {
  int id = 0;
};

bool RejectUnsyncNoDestructorWeakPtr(base::WeakPtr<SlotNode> w) {
  static const base::NoDestructor<base::WeakPtr<SlotNode>> kWeak(w);
  return kWeak->get() != nullptr;
}

class [[clang::annotate("rust::rc_atomic"),
        clang::annotate("rust::send"),
        clang::annotate("rust::sync")]] CustomImmutableBuf {
 public:
  void AddRef() const;
  void Release() const;
  int Len() const { return len_; }

 private:
  const int len_ = 4;
};

struct SingleThreadItem : public base::RefCounted<SingleThreadItem> {
  int val = 1;

 private:
  friend class base::RefCounted<SingleThreadItem>;
  ~SingleThreadItem() = default;
};

int AcceptCustomAtomicRefCountedStatic() {
  static const base::NoDestructor<scoped_refptr<CustomImmutableBuf>> kBuf;
  return *kBuf ? (*kBuf)->Len() : 0;
}

int RejectSingleThreadedRefCountedStatic() {
  static const base::NoDestructor<scoped_refptr<SingleThreadItem>> kItem;
  return *kItem ? (*kItem)->val : 0;
}

int RejectUnsynchronizedMutableScalarStatic() {
  static int counter = 0;
  ++counter;
  return counter;
}

int RejectUnsynchronizedMutableVectorStatic(int v) {
  static base::NoDestructor<std::vector<int>> items;
  items->push_back(v);
  return static_cast<int>(items->size());
}

int AcceptPlainThreadLocalCounter() {
  thread_local int tls_counter = 0;
  ++tls_counter;
  return tls_counter;
}

class ScottMeyersTable {
 public:
  const int* Find(size_t idx) const {
    return idx < items_.size() ? &items_[idx] : nullptr;
  }

  int* Find(size_t idx) {
    return const_cast<int*>(std::as_const(*this).Find(idx));
  }

  void Clear() { items_.clear(); }

  const int* FallbackPtr(bool ok) const { return ok ? &fallback_ : nullptr; }

  const int* FixedSlot(size_t idx) const {
    return idx < 2 ? &fixed_[idx] : nullptr;
  }

 private:
  std::vector<int> items_ = {1, 2, 3};
  int fallback_ = 0;
  int fixed_[2] = {4, 5};
};

void AcceptScottMeyersMutWrite(ScottMeyersTable& table) {
  if (int* p = table.Find(0)) {
    *p = 7;
  }
  table.Clear();
}

void AcceptScottMeyersIfDeclElse(ScottMeyersTable& table) {
  if (int* p = table.Find(0)) {
    *p = 9;
  } else {
    table.Clear();
  }
}

int RejectWhileDeclBodyUseAfterMove(ScottMeyersTable& table,
                                    std::unique_ptr<int> p) {
  int total = 0;
  while (int* slot = table.Find(0)) {
    ConsumeOwnedInt(std::move(p));
    total += *slot + *p;
    break;
  }
  return total;
}

int AcceptScottMeyersEarlyNullClear(ScottMeyersTable& table) {
  int* p = table.Find(0);
  if (!p) {
    table.Clear();
    return 0;
  }
  return *p;
}

int RejectScottMeyersBorrowAcrossClear(ScottMeyersTable& table) {
  int* p = table.Find(0);
  table.Clear();
  return p ? *p : 0;
}

class AntiScottMeyers {
 public:
  int* FindMut(size_t idx) {
    return idx < items_.size() ? &items_[idx] : nullptr;
  }

  const int* RejectAntiScottMeyersInConst(size_t idx) const {
    return const_cast<AntiScottMeyers*>(this)->FindMut(idx);
  }

 private:
  std::vector<int> items_ = {1};
};

void RejectConstCastOnConstParam(const int* p) {
  if (p) {
    *const_cast<int*>(p) = 1;
  }
}

int AcceptConstAddingConstCast(int* p) {
  const int* cp = const_cast<const int*>(p);
  return cp ? *cp : 0;
}

#define OXID_TEST_INT_CONST 42
#define OXID_TEST_BOOL_CONST true

int AcceptMacroLiterals() {
  bool ok = OXID_TEST_BOOL_CONST;
  return ok ? OXID_TEST_INT_CONST : 0;
}

#define OXID_DEFINE_SAFE_ADDER(fn_name) \
  int fn_name(int a, int b) {           \
    int sum = a + b;                    \
    return sum;                         \
  }

#define OXID_DEFINE_USE_AFTER_MOVE(fn_name)       \
  int fn_name(std::unique_ptr<int> p) {           \
    ConsumeOwnedInt(std::move(p));                \
    return *p;                                    \
  }

OXID_DEFINE_SAFE_ADDER(MacroBodySafeAdder)
OXID_DEFINE_USE_AFTER_MOVE(MacroBodyRejectUseAfterMove)

#undef OXID_DEFINE_USE_AFTER_MOVE
#undef OXID_DEFINE_SAFE_ADDER
#undef OXID_TEST_BOOL_CONST
#undef OXID_TEST_INT_CONST

}  // namespace oxidizable_testdata
