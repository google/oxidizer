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
#include "base/functional/bind.h"
#include "base/functional/callback.h"
#include "base/memory/raw_ptr.h"
#include "base/memory/weak_ptr.h"

namespace {

struct Receiver {
  void Use() const { CHECK_EQ(*timebase_, 48000); }
  std::unique_ptr<int> timebase_ = std::make_unique<int>(48000);
};

struct C {
  void Start(MayBeDangling<Receiver> r) {
    if (flushing_) {
      cb_ = base::BindOnce(&C::Start, weak_factory_.GetWeakPtr(),
                           base::UnsafeDangling(r.get()));
      return;
    }
    r->Use();
  }

  void OnReceiverDestroying() {
    if (!flushing_) {
      flushing_ = true;
    }
  }

  void OnFlushComplete() {
    flushing_ = false;
    if (cb_) {
      std::move(cb_).Run();
    }
  }

  bool flushing_ = true;
  base::OnceClosure cb_;
  base::WeakPtrFactory<C> weak_factory_{this};
};

}  // namespace

int main() {
  C c;
  auto r = std::make_unique<Receiver>();
  c.Start(r.get());
  c.OnReceiverDestroying();
  r.reset();
  c.OnFlushComplete();
  return 0;
}
