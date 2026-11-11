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
#include "base/containers/flat_map.h"
#include "base/functional/bind.h"
#include "base/memory/raw_ref.h"
#include "base/threading/thread.h"

namespace {

struct R {
  void Use() const { CHECK_EQ(*rules_, 42); }
  std::unique_ptr<int> rules_ = std::make_unique<int>(42);
};

struct M {
  void OnCreated(int k) { m_.emplace(k, std::make_unique<R>()); }
  void OnRemoved(int k) { m_.erase(k); }

  R* Get(int k) const {
    auto it = m_.find(k);
    return it == m_.end() ? nullptr : it->second.get();
  }

  base::flat_map<int, std::unique_ptr<R>> m_;
};

struct P {
  explicit P(M& m) : m_(m) {}

  void Run(int k) {
    if (R* r = m_->Get(k)) {
      r->Use();
    }
  }

  const raw_ref<M> m_;
};

}  // namespace

int main() {
  M m;
  base::Thread worker("worker");
  worker.Start();

  for (int i = 0; i < 20000; ++i) {
    int key = i % 8;
    m.OnCreated(key);
    auto p = std::make_unique<P>(m);
    worker.task_runner()->PostTask(
        FROM_HERE, base::BindOnce(&P::Run, std::move(p), key));
    m.OnRemoved(key);
  }

  worker.Stop();
  return 0;
}
