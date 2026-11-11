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

#ifndef TOOLS_OXIDIZABLE_OXID_KERNEL_CONTRACTS_H_
#define TOOLS_OXIDIZABLE_OXID_KERNEL_CONTRACTS_H_

struct __attribute__((annotate("rust::atomic"))) refcount_struct;
struct __attribute__((annotate("rust::atomic"))) static_key;
struct __attribute__((annotate("rust::atomic"))) static_key_true;
struct __attribute__((annotate("rust::atomic"))) static_key_false;
struct __attribute__((annotate("rust::atomic"))) lock_class_key;
struct __attribute__((annotate("rust::atomic"))) ratelimit_state;
struct __attribute__((annotate("rust::atomic"))) _ddebug;
struct __attribute__((annotate("rust::atomic"))) tracepoint;

struct __attribute__((annotate("rust::lock"))) spinlock;
struct __attribute__((annotate("rust::lock"))) raw_spinlock;
struct __attribute__((annotate("rust::lock"))) mutex;
struct __attribute__((annotate("rust::lock"))) rw_semaphore;

#endif  // TOOLS_OXIDIZABLE_OXID_KERNEL_CONTRACTS_H_
