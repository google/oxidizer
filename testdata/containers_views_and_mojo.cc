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

#include <utility>
#include <vector>

#include "base/containers/circular_deque.h"
#include "base/containers/flat_map.h"
#include "base/containers/flat_set.h"
#include "base/functional/bind.h"
#include "base/memory/unsafe_shared_memory_region.h"
#include "base/memory/weak_ptr.h"
#include "base/task/thread_pool.h"
#include "components/discardable_memory/public/mojom/discardable_shared_memory_manager.mojom.h"
#include "mojo/public/cpp/bindings/receiver.h"
#include "mojo/public/cpp/bindings/remote.h"
#include "mojo/public/cpp/bindings/shared_remote.h"
#include "third_party/abseil-cpp/absl/container/flat_hash_map.h"
#include "third_party/abseil-cpp/absl/container/inlined_vector.h"
#include "third_party/abseil-cpp/absl/types/span.h"

namespace oxidizable_testdata {

void ConsumeOwnedContainers(base::flat_map<int, int> fm,
                            base::flat_set<int> fs,
                            base::circular_deque<int> cd,
                            absl::InlinedVector<int, 4> iv,
                            absl::flat_hash_map<int, int> fhm) {}

void AcceptPostOwnedPlainContainers() {
  base::flat_map<int, int> fm;
  base::flat_set<int> fs;
  base::circular_deque<int> cd;
  absl::InlinedVector<int, 4> iv;
  absl::flat_hash_map<int, int> fhm;
  base::ThreadPool::PostTask(
      FROM_HERE,
      base::BindOnce(&ConsumeOwnedContainers, std::move(fm), std::move(fs),
                     std::move(cd), std::move(iv), std::move(fhm)));
}

void ConsumeRawPtrVector(absl::InlinedVector<int*, 4> iv) {}

void RejectPostInlinedVectorOfRawPtr(int* p) {
  absl::InlinedVector<int*, 4> iv;
  iv.push_back(p);
  base::ThreadPool::PostTask(
      FROM_HERE, base::BindOnce(&ConsumeRawPtrVector, std::move(iv)));
}

absl::Span<const int> RejectReturnDanglingAbslSpan() {
  std::vector<int> local = {1, 2, 3};
  absl::Span<const int> view(local);
  return view;
}

int RejectInvalidatedAbslSpan() {
  std::vector<int> local = {1, 2, 3};
  absl::Span<const int> view(local);
  local.clear();
  return view.empty() ? 0 : 1;
}

absl::Span<const int> AcceptPassThroughAbslSpan(absl::Span<const int> input) {
  absl::Span<const int> tail = input.subspan(1);
  return tail;
}

class MojoEndpointClient
    : public discardable_memory::mojom::DiscardableSharedMemoryManager {
 public:
  void AllocateLockedDiscardableSharedMemory(
      uint32_t size,
      int32_t id,
      AllocateLockedDiscardableSharedMemoryCallback callback) override {}
  void DeletedDiscardableSharedMemory(int32_t id) override {}

  void OnReply(base::UnsafeSharedMemoryRegion region) {}
  void OnDisconnect() {}

  void AcceptRemoteReplyWithWeakPtr() {
    remote_->AllocateLockedDiscardableSharedMemory(
        4096, 1,
        base::BindOnce(&MojoEndpointClient::OnReply,
                       weak_factory_.GetWeakPtr()));
  }

  void RejectRemoteReplyWithUnretained() {
    remote_->AllocateLockedDiscardableSharedMemory(
        4096, 1,
        base::BindOnce(&MojoEndpointClient::OnReply, base::Unretained(this)));
  }

  void RejectSharedRemoteReplyWithWeakPtr() {
    shared_remote_->AllocateLockedDiscardableSharedMemory(
        4096, 1,
        base::BindOnce(&MojoEndpointClient::OnReply,
                       weak_factory_.GetWeakPtr()));
  }

  void AcceptReceiverDisconnectWithWeakPtr() {
    receiver_.set_disconnect_handler(base::BindOnce(
        &MojoEndpointClient::OnDisconnect, weak_factory_.GetWeakPtr()));
  }

  void RejectReceiverDisconnectWithUnretained() {
    receiver_.set_disconnect_handler(base::BindOnce(
        &MojoEndpointClient::OnDisconnect, base::Unretained(this)));
  }

 private:
  mojo::Remote<discardable_memory::mojom::DiscardableSharedMemoryManager>
      remote_;
  mojo::SharedRemote<discardable_memory::mojom::DiscardableSharedMemoryManager>
      shared_remote_;
  mojo::Receiver<discardable_memory::mojom::DiscardableSharedMemoryManager>
      receiver_{this};
  base::WeakPtrFactory<MojoEndpointClient> weak_factory_{this};
};

}  // namespace oxidizable_testdata
