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

#include <list>
#include <memory>

#include "base/at_exit.h"
#include "base/check.h"
#include "base/functional/bind.h"
#include "base/lazy_instance.h"
#include "base/memory/ref_counted.h"
#include "base/memory/scoped_refptr.h"
#include "base/task/single_thread_task_runner.h"
#include "base/threading/thread.h"

namespace {

struct H;
base::LazyInstance<std::list<H*>>::DestructorAtExit g_list =
    LAZY_INSTANCE_INITIALIZER;

struct H {
  explicit H(int id) : id_(id), handle_(std::make_unique<int>(id)) {
    g_list.Get().push_back(this);
  }
  ~H() { g_list.Get().remove(this); }

  static H* FromID(int id) {
    for (H* h : *g_list.Pointer()) {
      if (h->id_ == id) {
        return h;
      }
    }
    return nullptr;
  }

  int Handle() const { return *handle_; }

  int id_;
  std::unique_ptr<int> handle_;
};

struct F : base::RefCountedThreadSafe<F> {
  void Run(int id) {
    io_runner_->PostTask(
        FROM_HERE, base::BindOnce(&F::GetOnIO, base::WrapRefCounted(this), id));
  }

  void GetOnIO(int id) {
    if (H* h = H::FromID(id)) {
      CHECK_EQ(h->Handle(), id);
    }
  }

  scoped_refptr<base::SingleThreadTaskRunner> io_runner_;

 private:
  friend class base::RefCountedThreadSafe<F>;
  ~F() = default;
};

}  // namespace

int main() {
  base::AtExitManager at_exit;
  base::Thread io_thread("io");
  io_thread.Start();

  auto f = base::MakeRefCounted<F>();
  f->io_runner_ = io_thread.task_runner();

  for (int i = 0; i < 20000; ++i) {
    auto h = std::make_unique<H>(i % 4);
    f->Run(i % 4);
  }

  io_thread.Stop();
  return 0;
}
