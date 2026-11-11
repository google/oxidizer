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
#include <vector>

#include "base/check.h"
#include "base/functional/bind.h"
#include "base/memory/ref_counted.h"
#include "base/memory/scoped_refptr.h"
#include "base/memory/weak_ptr.h"
#include "base/task/sequenced_task_runner.h"
#include "base/threading/platform_thread.h"
#include "base/threading/thread.h"
#include "base/time/time.h"

namespace {

struct D : base::RefCountedThreadSafe<D> {
  explicit D(scoped_refptr<base::SequencedTaskRunner> worker)
      : runner_(std::move(worker)) {}

  void Transform(int frame) {
    q_.push_back(frame);
    runner_->PostTask(
        FROM_HERE, base::BindOnce(&D::Flush, weak_factory_.GetWeakPtr()));
  }

  void Flush() {
    base::PlatformThread::Sleep(base::Microseconds(30));
    CHECK(alive_);
    q_.clear();
  }

  scoped_refptr<base::SequencedTaskRunner> runner_;
  std::vector<int> q_;
  std::unique_ptr<int> alive_ = std::make_unique<int>(1);
  base::WeakPtrFactory<D> weak_factory_{this};

 private:
  friend class base::RefCountedThreadSafe<D>;
  ~D() = default;
};

}  // namespace

int main() {
  base::Thread worker("worker");
  worker.Start();

  for (int i = 0; i < 1000; ++i) {
    auto d = base::MakeRefCounted<D>(worker.task_runner());
    worker.task_runner()->PostTask(
        FROM_HERE, base::BindOnce(&D::Transform, d, i));
    base::PlatformThread::Sleep(base::Microseconds(10));
    d.reset();
  }

  worker.Stop();
  return 0;
}
