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
#include <set>
#include <utility>
#include <vector>

#include "base/check.h"
#include "base/functional/bind.h"
#include "base/functional/callback.h"
#include "base/memory/weak_ptr.h"
#include "base/run_loop.h"
#include "base/task/sequenced_task_runner.h"
#include "base/task/single_thread_task_executor.h"

namespace {

struct Info {
  explicit Info(int id) : id_(id), payload_(16, id) {}
  bool operator<(const Info& o) const { return id_ < o.id_; }
  int id_;
  std::vector<int> payload_;
};

struct Sorter {
  void Sort(base::OnceClosure cb) {
    base::SequencedTaskRunner::GetCurrentDefault()->PostTask(FROM_HERE,
                                                             std::move(cb));
  }
};

struct T {
  using Iter = std::set<Info>::iterator;

  void Start(int x, base::OnceClosure quit) {
    auto insertion_result = s_.emplace(x);
    sorter_->Sort(base::BindOnce(&T::OnSorted, weak_factory_.GetWeakPtr(),
                                 insertion_result.first, std::move(quit)));
  }

  void Cancel(int x) {
    s_.erase(Info(x));
    for (int i = 100; i < 200; ++i) {
      s_.emplace(i);
    }
  }

  void OnSorted(Iter it, base::OnceClosure quit) {
    CHECK_EQ(it->payload_.front(), it->id_);
    if (s_.find(*it) != s_.end()) {
      s_.erase(it);
    }
    std::move(quit).Run();
  }

  std::set<Info> s_;
  std::unique_ptr<Sorter> sorter_ = std::make_unique<Sorter>();
  base::WeakPtrFactory<T> weak_factory_{this};
};

}  // namespace

int main() {
  base::SingleThreadTaskExecutor executor;
  base::RunLoop loop;

  T t;
  t.Start(1, loop.QuitClosure());
  t.Cancel(1);
  loop.Run();
  return 0;
}
