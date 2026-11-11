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

#include <stdint.h>

#include <memory>
#include <string_view>
#include <utility>
#include <vector>

#include "base/containers/circular_deque.h"
#include "base/functional/bind.h"
#include "base/memory/raw_ref.h"
#include "base/threading/thread.h"

namespace {

struct D {
  void Write(std::string_view s) {
    if (q_.empty()) {
      q_.emplace_back();
    }
    q_.back().insert(q_.back().end(), s.begin(), s.end());
  }

  base::circular_deque<std::vector<uint8_t>> Take() {
    auto r = std::move(q_);
    q_.clear();
    return r;
  }

  base::circular_deque<std::vector<uint8_t>> q_;
};

struct LogSink {
  virtual ~LogSink() = default;
  virtual void Write(std::string_view s) = 0;
};

struct O : LogSink {
  explicit O(D& d) : d_(d) {}
  void Write(std::string_view s) override { d_->Write(s); }
  const raw_ref<D> d_;
};

struct Session {
  void SetSink(std::unique_ptr<LogSink> o) { o_ = std::move(o); }
  void Emit() { o_->Write("payload"); }
  std::unique_ptr<LogSink> o_;
};

struct T {
  void Start() { pc_->SetSink(std::make_unique<O>(d_)); }
  void Flush() { d_.Take(); }

  D d_;
  std::unique_ptr<Session> pc_ = std::make_unique<Session>();
};

}  // namespace

int main() {
  T t;
  t.Start();

  base::Thread worker("worker");
  worker.Start();

  for (int i = 0; i < 20000; ++i) {
    worker.task_runner()->PostTask(
        FROM_HERE,
        base::BindOnce(&Session::Emit, base::Unretained(t.pc_.get())));
    t.Flush();
  }

  worker.Stop();
  return 0;
}
