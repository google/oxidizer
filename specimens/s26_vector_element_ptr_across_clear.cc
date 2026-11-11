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
#include <string>
#include <utility>
#include <vector>

#include "base/check.h"
#include "base/functional/bind.h"
#include "base/functional/callback.h"
#include "base/memory/weak_ptr.h"
#include "base/run_loop.h"
#include "base/task/sequenced_task_runner.h"
#include "base/task/single_thread_task_executor.h"

namespace {

struct M {
  void SetText(std::string s) {
    CHECK(slot_);
    *slot_ = std::move(s);
  }
  std::unique_ptr<std::string> slot_ = std::make_unique<std::string>();
};

struct Provider {
  void Fetch(base::OnceCallback<void(std::string)> cb) {
    base::SequencedTaskRunner::GetCurrentDefault()->PostTask(
        FROM_HERE, base::BindOnce(std::move(cb), "text"));
  }
};

struct P {
  void Update(M* m, base::OnceClosure quit) {
    provider_->Fetch(base::BindOnce(&P::OnText, weak_factory_.GetWeakPtr(), m,
                                  std::move(quit)));
  }

  void OnText(M* m, base::OnceClosure quit, std::string s) {
    m->SetText(std::move(s));
    std::move(quit).Run();
  }

  std::unique_ptr<Provider> provider_ = std::make_unique<Provider>();
  base::WeakPtrFactory<P> weak_factory_{this};
};

struct Result {
  Result() { v_.resize(1); }
  void Clear() {
    v_.clear();
    v_.shrink_to_fit();
  }
  void Read(P* p, size_t i, base::OnceClosure quit) {
    p->Update(&v_[i], std::move(quit));
  }
  std::vector<M> v_;
};

}  // namespace

int main() {
  base::SingleThreadTaskExecutor executor;
  base::RunLoop loop;

  P p;
  Result res;
  res.Read(&p, 0, loop.QuitClosure());
  res.Clear();
  loop.Run();
  return 0;
}
