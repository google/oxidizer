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
#include "base/functional/bind.h"
#include "base/memory/ref_counted.h"
#include "base/memory/scoped_refptr.h"
#include "base/threading/thread.h"

namespace {

struct Pool {
  static std::unique_ptr<Pool> Create() { return std::make_unique<Pool>(); }
  bool CreateFrame() {
    CHECK(buf_);
    return (++calls_ % 3) != 0;
  }
  std::unique_ptr<int> buf_ = std::make_unique<int>(1);
  int calls_ = 0;
};

struct R : base::RefCountedThreadSafe<R> {
  void Adapt() {
    if (!pool_) {
      pool_ = Pool::Create();
    }
    if (!pool_->CreateFrame()) {
      pool_.reset();
    }
  }

  std::unique_ptr<Pool> pool_;

 private:
  friend class base::RefCountedThreadSafe<R>;
  ~R() = default;
};

}  // namespace

int main() {
  auto r = base::MakeRefCounted<R>();
  base::Thread enc_a("enc_a");
  base::Thread enc_b("enc_b");
  enc_a.Start();
  enc_b.Start();

  for (int i = 0; i < 20000; ++i) {
    enc_a.task_runner()->PostTask(FROM_HERE, base::BindOnce(&R::Adapt, r));
    enc_b.task_runner()->PostTask(FROM_HERE, base::BindOnce(&R::Adapt, r));
  }

  enc_a.Stop();
  enc_b.Stop();
  return 0;
}
