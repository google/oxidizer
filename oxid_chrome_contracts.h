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

#ifndef TOOLS_OXIDIZABLE_OXID_CHROME_CONTRACTS_H_
#define TOOLS_OXIDIZABLE_OXID_CHROME_CONTRACTS_H_

// The JVM owns `*env` for the lifetime of the attached thread; no C++ scope in
// the analyzed TU owns it, so a callee holding on to the pointer does not
// outlive anything the borrow checker tracks here. Cross-thread misuse of a
// cached JNIEnv is not modeled.
struct [[clang::annotate("rust::runtime_owned")]] _JNIEnv;

// A `jobject` (and every handle class derived from `_jobject` in jni.h) is a
// JVM reference handle. The referent is a Java object owned by the JVM; the
// handle's own validity (local vs. global ref) is managed by jni_zero's
// scoped refs. Neither is a C++ object any scope in the analyzed TU owns, so a
// callee keeping the handle does not outlive anything the borrow checker
// tracks here. Base classes are followed, so the subclasses inherit this.
class [[clang::annotate("rust::runtime_owned")]] _jobject;

namespace base {
namespace internal {
class [[clang::annotate("rust::send"),
        clang::annotate("rust::sync"),
        clang::annotate("rust::lock")]] CheckedLock;
template <class Key, class GetKeyFromValue, class KeyCompare, class Container>
class [[clang::annotate("rust::owns_args")]] flat_tree;
}  // namespace internal
template <class Key, class Mapped, class Compare, class Container>
class [[clang::annotate("rust::owns_args")]] flat_map;
template <class T>
class [[clang::annotate("rust::owns_args")]] circular_deque;
}  // namespace base

#if __has_include("absl/base/config.h")
#include "absl/base/config.h"
namespace absl {
ABSL_NAMESPACE_BEGIN
template <typename T, decltype(sizeof 0) N, typename A>
class [[clang::annotate("rust::owns_args")]] InlinedVector;
template <class K, class V, class Hash, class Eq, class Allocator>
class [[clang::annotate("rust::owns_args")]] flat_hash_map;
template <class T, class Hash, class Eq, class Allocator>
class [[clang::annotate("rust::owns_args")]] flat_hash_set;
template <class Key, class Value, class Hash, class Eq, class Alloc>
class [[clang::annotate("rust::owns_args")]] node_hash_map;
template <class T, class Hash, class Eq, class Alloc>
class [[clang::annotate("rust::owns_args")]] node_hash_set;
template <typename T>
class [[gsl::Pointer]] Span;
template <typename T>
class [[gsl::Pointer]] [[clang::annotate("rust::fn_mut")]] FunctionRef;
template <typename R, typename... Args>
class [[gsl::Pointer]]
[[clang::annotate("rust::fn_mut")]] FunctionRef<R(Args...)>;
ABSL_NAMESPACE_END
}  // namespace absl
#endif

// On builds with pointer compression (`CPPGC_POINTER_COMPRESSION`), Oilpan
// `BasicMember` (`Member`, `WeakMember`, `UntracedMember`) stores a 32-bit
// compressed offset rather than a raw pointer; `gsl::Pointer` marks it as a
// non-owning pointer wrapper (`!Send`, `!Sync`, lifetime-tracked).
namespace cppgc {
namespace internal {
template <typename T,
          typename WeaknessTag,
          typename WriteBarrierPolicy,
          typename CheckingPolicy,
          typename StorageType>
class [[gsl::Pointer]] BasicMember;
}  // namespace internal
}  // namespace cppgc

namespace blink {
class [[gsl::Pointer]] StringView;
template <typename T, __UINT32_TYPE__ kInlineCapacity, typename Allocator>
class [[clang::annotate("rust::owns_args")]] Vector;
template <typename T, __UINT32_TYPE__ kInlineCapacity, typename Allocator>
class [[clang::annotate("rust::owns_args")]] Deque;
template <typename KeyArg,
          typename MappedArg,
          typename KeyTraitsArg,
          typename MappedTraitsArg,
          typename Allocator>
class [[clang::annotate("rust::owns_args")]] HashMap;
template <typename ValueArg, typename TraitsArg, typename Allocator>
class [[clang::annotate("rust::owns_args")]] HashSet;
}  // namespace blink

#endif  // TOOLS_OXIDIZABLE_OXID_CHROME_CONTRACTS_H_
