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
#include "base/sequence_checker.h"
#include "base/task/single_thread_task_executor.h"
#include "base/threading/thread.h"

namespace {

struct U {
  void Upload() {
    DCHECK_CALLED_ON_VALID_SEQUENCE(seq_);
    CHECK_EQ(*alive_, 1);
  }
  SEQUENCE_CHECKER(seq_);
  std::unique_ptr<int> alive_ = std::make_unique<int>(1);
  base::WeakPtrFactory<U> weak_factory_{this};
};

struct E {
  explicit E(base::WeakPtr<U> u) : u_(std::move(u)) {}
  ~E() {
    if (u_) {
      u_->Upload();
    }
  }
  base::WeakPtr<U> u_;
};

struct Handler {
  explicit Handler(base::Thread* bg) : bg_(bg) {}

  void Execute(base::OnceClosure cb) {
    bg_->task_runner()->PostTask(
        FROM_HERE, base::BindOnce([](base::OnceClosure dropped_on_bg) {},
                                  std::move(cb)));
  }

  raw_ptr<base::Thread> bg_;
};

struct S {
  explicit S(Handler* handler) : handler_(handler) {}

  void Start(base::WeakPtr<U> u) {
    auto e = std::make_unique<E>(std::move(u));
    handler_->Execute(
        base::BindOnce(&S::OnDone, weak_factory_.GetWeakPtr(), std::move(e)));
  }

  void OnDone(std::unique_ptr<E> /*e*/) {}

  raw_ptr<Handler> handler_;
  base::WeakPtrFactory<S> weak_factory_{this};
};

}  // namespace

int main() {
  base::SingleThreadTaskExecutor ui_executor;
  base::Thread bg("worker");
  bg.Start();

  U u;
  Handler handler(&bg);
  S s(&handler);
  s.Start(u.weak_factory_.GetWeakPtr());

  bg.Stop();
  return 0;
}
