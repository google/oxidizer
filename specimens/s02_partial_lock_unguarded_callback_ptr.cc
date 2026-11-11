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
#include "base/memory/raw_ptr.h"
#include "base/synchronization/lock.h"
#include "base/thread_annotations.h"
#include "base/threading/platform_thread.h"
#include "base/threading/thread.h"
#include "base/time/time.h"

namespace {

struct Transport {
  void PullData() { CHECK_EQ(*alive_, 1); }
  std::unique_ptr<int> alive_ = std::make_unique<int>(1);
};

struct DataSource {
  virtual ~DataSource() = default;
  virtual void Pull() = 0;
};

struct R {
  void Initialize(DataSource* s) { s_ = s; }
  void Pump() { s_->Pull(); }
  raw_ptr<DataSource> s_ = nullptr;
};

struct C : DataSource {
  void Init(R* r) {
    base::AutoLock l(lock_);
    playing_ = true;
    r->Initialize(this);
  }

  void RegisterCallback(Transport* cb) {
    base::AutoLock l(lock_);
    cb_ = cb;
  }

  void Pull() override {
    {
      base::AutoLock l(lock_);
      if (!playing_) {
        return;
      }
    }
    base::PlatformThread::Sleep(base::Microseconds(50));
    cb_->PullData();
  }

  base::Lock lock_;
  bool playing_ GUARDED_BY(lock_) = false;
  raw_ptr<Transport> cb_ = nullptr;
};

}  // namespace

int main() {
  R r;
  C c;
  c.Init(&r);

  base::Thread worker_thread("worker");
  worker_thread.Start();

  for (int i = 0; i < 500; ++i) {
    auto t = std::make_unique<Transport>();
    c.RegisterCallback(t.get());
    worker_thread.task_runner()->PostTask(
        FROM_HERE, base::BindOnce(&R::Pump, base::Unretained(&r)));
    base::PlatformThread::Sleep(base::Microseconds(10));
    c.RegisterCallback(nullptr);
  }

  worker_thread.Stop();
  return 0;
}
