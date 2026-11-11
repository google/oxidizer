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
#include "base/memory/scoped_refptr.h"
#include "base/memory/weak_ptr.h"
#include "base/task/sequenced_task_runner.h"
#include "base/threading/platform_thread.h"
#include "base/threading/thread.h"
#include "base/time/time.h"

namespace {

struct Reader {
  virtual ~Reader() = default;
  virtual void Init() = 0;
};

struct D : Reader {
  explicit D(scoped_refptr<base::SequencedTaskRunner> runner)
      : runner_(std::move(runner)) {}

  void Init() override {
    runner_->PostTask(
        FROM_HERE, base::BindOnce(&D::OnInit, weak_factory_.GetWeakPtr()));
  }

  void OnInit() {
    base::PlatformThread::Sleep(base::Microseconds(30));
    CHECK_EQ(*state_, 1);
  }

  scoped_refptr<base::SequencedTaskRunner> runner_;
  std::unique_ptr<int> state_ = std::make_unique<int>(1);
  base::WeakPtrFactory<D> weak_factory_{this};
};

struct M {
  explicit M(std::unique_ptr<Reader> d) : d_(std::move(d)) {}
  ~M() = default;
  std::unique_ptr<Reader> d_;
};

}  // namespace

int main() {
  base::Thread worker_thread("worker");
  worker_thread.Start();

  for (int i = 0; i < 1000; ++i) {
    auto d = std::make_unique<D>(worker_thread.task_runner());
    d->Init();
    auto m = std::make_unique<M>(std::move(d));
    base::PlatformThread::Sleep(base::Microseconds(10));
    m.reset();
  }

  worker_thread.Stop();
  return 0;
}
