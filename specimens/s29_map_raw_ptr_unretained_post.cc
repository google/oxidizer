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

#include <map>
#include <memory>
#include <utility>

#include "base/check.h"
#include "base/functional/bind.h"
#include "base/memory/scoped_refptr.h"
#include "base/run_loop.h"
#include "base/task/sequenced_task_runner.h"
#include "base/task/single_thread_task_executor.h"

namespace {

struct W {
  void OnEvent() { CHECK_EQ(*ctx_, 1); }
  std::unique_ptr<int> ctx_ = std::make_unique<int>(1);
};

struct List {
  void Add(W* w, scoped_refptr<base::SequencedTaskRunner> r) {
    m_[w] = std::move(r);
  }

  void Notify() {
    for (const auto& [w, r] : m_) {
      r->PostTask(FROM_HERE, base::BindOnce(&W::OnEvent, base::Unretained(w)));
    }
  }

  std::map<W*, scoped_refptr<base::SequencedTaskRunner>> m_;
};

struct M {
  void Init(List* l, scoped_refptr<base::SequencedTaskRunner> r) {
    l->Add(w_.get(), std::move(r));
  }
  std::unique_ptr<W> w_ = std::make_unique<W>();
};

}  // namespace

int main() {
  base::SingleThreadTaskExecutor executor;
  base::RunLoop loop;

  List list;
  {
    M m;
    m.Init(&list, base::SequencedTaskRunner::GetCurrentDefault());
    list.Notify();
  }

  base::SequencedTaskRunner::GetCurrentDefault()->PostTask(FROM_HERE,
                                                           loop.QuitClosure());
  loop.Run();
  return 0;
}
