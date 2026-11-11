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
#include "base/memory/weak_ptr.h"
#include "base/threading/platform_thread.h"
#include "base/threading/thread.h"
#include "base/time/time.h"

namespace {

struct F {
  void Use() { CHECK_EQ(*alive_, 1); }
  std::unique_ptr<int> alive_ = std::make_unique<int>(1);
  base::WeakPtrFactory<F> weak_factory_{this};
};

struct B {
  explicit B(F* f) : f_(f->weak_factory_.GetWeakPtr()) {}

  void Allocate() {
    if (f_) {
      base::PlatformThread::Sleep(base::Microseconds(30));
      f_->Use();
    }
  }

  base::WeakPtr<F> f_;
};

}  // namespace

int main() {
  base::Thread drdc("worker");
  drdc.Start();

  for (int i = 0; i < 1000; ++i) {
    auto f = std::make_unique<F>();
    auto b = std::make_unique<B>(f.get());
    drdc.task_runner()->PostTask(FROM_HERE,
                                 base::BindOnce(&B::Allocate, std::move(b)));
    base::PlatformThread::Sleep(base::Microseconds(10));
    f.reset();
  }

  drdc.Stop();
  return 0;
}
