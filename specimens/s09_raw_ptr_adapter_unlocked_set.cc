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

#include "base/check.h"
#include "base/functional/bind.h"
#include "base/memory/raw_ptr.h"
#include "base/memory/ref_counted.h"
#include "base/memory/scoped_refptr.h"
#include "base/threading/thread.h"

namespace {

struct Ext : base::RefCountedThreadSafe<Ext> {
  explicit Ext(int id) : id_(id), perm_(std::make_unique<int>(id)) {}
  int ReadValue() const { return *perm_; }
  int id_;
  std::unique_ptr<int> perm_;

 private:
  friend class base::RefCountedThreadSafe<Ext>;
  ~Ext() = default;
};

struct Store {
  void AddOnUI(scoped_refptr<const Ext> e) { s_.insert(std::move(e)); }
  void RemoveOnUI(const scoped_refptr<const Ext>& e) { s_.erase(e); }
  const std::set<scoped_refptr<const Ext>>& enabled() const { return s_; }
  std::set<scoped_refptr<const Ext>> s_;
};

struct P {
  explicit P(Store* r) : r_(r) {}

  void ReadAll() const {
    for (const scoped_refptr<const Ext>& e : r_->enabled()) {
      CHECK_GE(e->ReadValue(), 0);
    }
  }

  raw_ptr<Store> r_;
};

}  // namespace

int main() {
  Store reg;
  P p(&reg);

  base::Thread pool("worker");
  pool.Start();

  for (int i = 0; i < 20000; ++i) {
    auto e = base::MakeRefCounted<const Ext>(i);
    reg.AddOnUI(e);
    pool.task_runner()->PostTask(
        FROM_HERE, base::BindOnce(&P::ReadAll, base::Unretained(&p)));
    reg.RemoveOnUI(e);
  }

  pool.Stop();
  return 0;
}
