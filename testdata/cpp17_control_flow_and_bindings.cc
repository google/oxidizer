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
#include <map>
#include <utility>
#include <vector>

namespace oxidizable_testdata {

enum class Mode {
  kIdle,
  kActive,
};

struct Item {
  int id = 0;
  int weight = 0;
};

int ExhaustiveSwitchAndInitStmt(int x, Mode m) {
  if (int doubled = x * 2; doubled > 10) {
    switch (Mode cur = m; cur) {
      case Mode::kIdle:
        return doubled;
      case Mode::kActive:
        return doubled + 1;
    }
  }
  return 0;
}

struct Cursor {
  int* Next() { return idx < 2 ? &vals[idx++] : nullptr; }
  int vals[2] = {3, 4};
  int idx = 0;
};

int SumViaWhileDecl() {
  Cursor c;
  int sum = 0;
  while (int* p = c.Next()) {
    sum += *p;
  }
  return sum;
}

int StructuredBindingsAndByValueRange(const std::map<int, int>& table) {
  std::pair<int, int> seed{1, 2};
  auto [base_a, base_b] = seed;
  int total = base_a + base_b;
  for (const auto& [k, v] : table) {
    total += k + v;
  }
  for (Item item : std::vector<Item>{{3, 4}, {5, 6}}) {
    total += item.id + item.weight;
  }
  return total;
}

class BindingHolder {
 public:
  int RejectBindingHeldAcrossClear() {
    const auto& [k, v] = *entries_.begin();
    entries_.clear();
    return k + v;
  }

  void AcceptInnerBlockAliasCleanup() {
    {
      const int& r = count_;
      if (r < 0) {
        return;
      }
    }
    Mutate();
  }

  void Mutate() { count_ += 1; }

 private:
  std::map<int, int> entries_;
  int count_ = 0;
};

int ReadConstArrayAndAtomicStatic(int idx) {
  static constexpr int kWeights[3] = {10, 20, 30};
  static std::atomic<int> g_hits{0};
  g_hits.fetch_add(1, std::memory_order_relaxed);
  return kWeights[idx % 3];
}

int UnnamedParameters(int, int, int used) {
  return used + 1;
}

}  // namespace oxidizable_testdata
