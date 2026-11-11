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
#include "base/containers/circular_deque.h"
#include "base/functional/bind.h"
#include "base/memory/raw_ptr.h"
#include "base/synchronization/lock.h"
#include "base/thread_annotations.h"
#include "base/threading/thread.h"

namespace {

struct SinkCallback {
  virtual ~SinkCallback() = default;
  virtual void OnDone(int v) = 0;
};

struct Worker {
  void RegisterCallback(SinkCallback* cb) { cb_ = cb; }
  void NotifyFromWorker(int v) { cb_->OnDone(v); }
  raw_ptr<SinkCallback> cb_ = nullptr;
};

struct C : SinkCallback {
  void Init() {
    stats_.clear();
    e_->RegisterCallback(this);
  }

  void Submit(int id) {
    base::AutoLock l(lock_);
    q_.push_back(id);
  }

  void Release() {
    if (!stats_.empty()) {
      CHECK_GE(stats_.back(), 0);
      stats_.clear();
      stats_.shrink_to_fit();
    }
  }

  void OnDone(int v) override {
    {
      base::AutoLock l(lock_);
      if (!q_.empty()) {
        q_.pop_front();
      }
    }
    stats_.push_back(v);
  }

  std::unique_ptr<Worker> e_ = std::make_unique<Worker>();
  base::Lock lock_;
  base::circular_deque<int> q_ GUARDED_BY(lock_);
  std::vector<int> stats_;
};

}  // namespace

int main() {
  C c;
  c.Init();

  base::Thread worker("worker");
  worker.Start();

  for (int i = 0; i < 20000; ++i) {
    c.Submit(i);
    worker.task_runner()->PostTask(
        FROM_HERE,
        base::BindOnce(&Worker::NotifyFromWorker,
                       base::Unretained(c.e_.get()), i));
    c.Release();
  }

  worker.Stop();
  return 0;
}
