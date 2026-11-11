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
#include "base/functional/callback.h"
#include "base/memory/raw_ptr.h"

namespace {

struct RawCallback {
  explicit RawCallback(base::RepeatingClosure cb) : cb_(std::move(cb)) {}

  static void CallUnbound(void* userdata) {
    static_cast<RawCallback*>(userdata)->cb_.Run();
  }

  void* AsUserdata() { return this; }
  base::RepeatingClosure cb_;
};

struct CDispatcher {
  using FnPtr = void (*)(void*);

  void SetCallback(FnPtr fn, void* userdata) {
    fn_ = fn;
    userdata_ = userdata;
  }

  void FireError() { fn_(userdata_); }

  FnPtr fn_ = nullptr;
  raw_ptr<void, DisableDanglingPtrDetection> userdata_ = nullptr;
};

struct P {
  P()
      : cb_(std::make_unique<RawCallback>(
            base::BindRepeating(&P::OnError, base::Unretained(this)))) {}

  void OnError() { CHECK_EQ(*device_, 1); }

  std::unique_ptr<int> device_ = std::make_unique<int>(1);
  std::unique_ptr<RawCallback> cb_;
};

struct A {
  std::unique_ptr<P> CreateEndpoint() {
    auto p = std::make_unique<P>();
    wire_.SetCallback(&RawCallback::CallUnbound,
                                     p->cb_->AsUserdata());
    return p;
  }

  CDispatcher wire_;
};

}  // namespace

int main() {
  A a;
  {
    std::unique_ptr<P> p = a.CreateEndpoint();
  }
  a.wire_.FireError();
  return 0;
}
