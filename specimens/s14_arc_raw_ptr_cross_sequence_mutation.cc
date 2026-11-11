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
#include "base/memory/raw_ptr.h"
#include "base/memory/ref_counted.h"
#include "base/memory/scoped_refptr.h"
#include "base/sequence_checker.h"
#include "base/task/single_thread_task_runner.h"
#include "base/threading/thread.h"

namespace {

struct Actor {
  void Process() {
    DCHECK_CALLED_ON_VALID_SEQUENCE(seq_);
    buf_.push_back(1);
    CHECK(!buf_.empty());
    buf_.clear();
    buf_.shrink_to_fit();
  }
  SEQUENCE_CHECKER(seq_);
  std::vector<int> buf_;
};

struct H : base::RefCountedThreadSafe<H> {
  void Init(Actor* w) {
    w_ = w;
    bg_thread_ = std::make_unique<base::Thread>("bg");
    bg_thread_->Start();
    runner_ = bg_thread_->task_runner();
  }

  void PrepareRunner(
      scoped_refptr<base::SingleThreadTaskRunner> /*target_runner*/) {
    // Missing update: runner_ = target_runner;
  }

  void Start() {
    runner_->PostTask(
        FROM_HERE, base::BindOnce(&H::Render, base::WrapRefCounted(this)));
  }

  void Render() { w_->Process(); }

  std::unique_ptr<base::Thread> bg_thread_;
  scoped_refptr<base::SingleThreadTaskRunner> runner_;
  raw_ptr<Actor> w_ = nullptr;

 private:
  friend class base::RefCountedThreadSafe<H>;
  ~H() = default;
};

}  // namespace

int main() {
  Actor w;
  DETACH_FROM_SEQUENCE(w.seq_);

  base::Thread worker_thread("worker");
  worker_thread.Start();

  auto h = base::MakeRefCounted<H>();
  h->Init(&w);
  h->PrepareRunner(worker_thread.task_runner());

  for (int i = 0; i < 20000; ++i) {
    worker_thread.task_runner()->PostTask(
        FROM_HERE, base::BindOnce(&Actor::Process, base::Unretained(&w)));
    h->Start();
  }

  worker_thread.Stop();
  h->bg_thread_->Stop();
  return 0;
}
