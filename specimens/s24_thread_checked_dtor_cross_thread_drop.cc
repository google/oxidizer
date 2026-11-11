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
#include "base/memory/ref_counted.h"
#include "base/memory/scoped_refptr.h"
#include "base/task/single_thread_task_runner.h"
#include "base/threading/thread.h"

namespace {

struct Adapter : base::RefCountedThreadSafe<Adapter> {
  explicit Adapter(scoped_refptr<base::SingleThreadTaskRunner> main_runner)
      : main_runner_(std::move(main_runner)) {}

  void DisposeOnMain() { CHECK(main_runner_->BelongsToCurrentThread()); }

  scoped_refptr<base::SingleThreadTaskRunner> main_runner_;

 private:
  friend class base::RefCountedThreadSafe<Adapter>;
  ~Adapter() = default;
};

struct R {
  explicit R(scoped_refptr<Adapter> adapter) : adapter_(std::move(adapter)) {}
  ~R() { adapter_->DisposeOnMain(); }
  scoped_refptr<Adapter> adapter_;
};

struct S : base::RefCountedThreadSafe<S> {
  explicit S(scoped_refptr<base::SingleThreadTaskRunner> main_runner)
      : main_runner_(std::move(main_runner)) {}

  void ReplaceOnWorker(std::unique_ptr<R> r) {
    main_runner_->PostTask(
        FROM_HERE, base::BindOnce(&S::OnDoneOnMain, base::WrapRefCounted(this),
                                  std::move(r)));
  }

  void OnDoneOnMain(std::unique_ptr<R> /*r*/) {}

  scoped_refptr<base::SingleThreadTaskRunner> main_runner_;

 private:
  friend class base::RefCountedThreadSafe<S>;
  ~S() = default;
};

}  // namespace

int main() {
  base::Thread main_thread("main");
  base::Thread worker_thread("worker");
  main_thread.Start();
  worker_thread.Start();

  auto adapter = base::MakeRefCounted<Adapter>(main_thread.task_runner());
  auto s = base::MakeRefCounted<S>(main_thread.task_runner());
  auto r = std::make_unique<R>(adapter);

  main_thread.Stop();

  worker_thread.task_runner()->PostTask(
      FROM_HERE, base::BindOnce(&S::ReplaceOnWorker, s, std::move(r)));
  worker_thread.Stop();
  return 0;
}
