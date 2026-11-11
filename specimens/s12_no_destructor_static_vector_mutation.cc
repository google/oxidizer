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

#include <vector>

#include "base/check.h"
#include "base/functional/bind.h"
#include "base/no_destructor.h"
#include "base/threading/thread.h"

namespace {

std::vector<int> InitItems() {
  return {1, -1, 2, -2, 3, -3, 4, -4};
}

std::vector<int> GetItems(int extra) {
  static base::NoDestructor<std::vector<int>> v(InitItems());
  v->push_back(extra);
  std::erase_if(*v, [](int x) { return x < 0; });
  return *v;
}

}  // namespace

int main() {
  base::Thread t1("w1");
  base::Thread t2("w2");
  t1.Start();
  t2.Start();

  for (int i = 0; i < 20000; ++i) {
    t1.task_runner()->PostTask(
        FROM_HERE, base::BindOnce([](int x) { CHECK(!GetItems(x).empty()); },
                                  (i % 2 == 0) ? -i : i));
    t2.task_runner()->PostTask(
        FROM_HERE, base::BindOnce([](int x) { CHECK(!GetItems(x).empty()); },
                                  (i % 2 == 0) ? i : -i));
  }

  t1.Stop();
  t2.Stop();
  return 0;
}
