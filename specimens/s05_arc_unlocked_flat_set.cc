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
#include "base/containers/flat_set.h"
#include "base/functional/bind.h"
#include "base/memory/ref_counted.h"
#include "base/memory/scoped_refptr.h"
#include "base/threading/thread.h"

namespace {

struct M {
  explicit M(int b) : base_( std::make_unique<int>(b)) {}
  int base() const { return *base_; }
  std::unique_ptr<int> base_;
};

struct Cmp {
  using is_transparent = void;
  bool operator()(const std::unique_ptr<M>& a,
                  const std::unique_ptr<M>& b) const {
    return a->base() < b->base();
  }
};

struct U : base::RefCountedThreadSafe<U> {
  base::flat_set<std::unique_ptr<M>, Cmp> s_;

 private:
  friend class base::RefCountedThreadSafe<U>;
  ~U() = default;
};

struct S {
  void Sample(int k) {
    u_->s_.insert(std::make_unique<M>(k));
    if (u_->s_.size() > 4) {
      u_->s_.erase(u_->s_.begin());
    }
    pool_.task_runner()->PostTask(
        FROM_HERE,
        base::BindOnce(
            [](scoped_refptr<U> u) {
              for (const auto& m : u->s_) {
                CHECK_GE(m->base(), 0);
              }
            },
            u_));
  }

  scoped_refptr<U> u_ = base::MakeRefCounted<U>();
  base::Thread pool_{"worker"};
};

}  // namespace

int main() {
  S s;
  s.pool_.Start();

  for (int i = 0; i < 20000; ++i) {
    s.Sample(i);
  }

  s.pool_.Stop();
  return 0;
}
