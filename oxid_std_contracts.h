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

#ifndef TOOLS_OXIDIZABLE_OXID_STD_CONTRACTS_H_
#define TOOLS_OXIDIZABLE_OXID_STD_CONTRACTS_H_

#if __has_include(<__config>)
#include <__config>
#if defined(_LIBCPP_BEGIN_NAMESPACE_STD)
_LIBCPP_BEGIN_NAMESPACE_STD
template <class _Tp>
struct default_delete;
template <class _Tp, class _Dp>
class [[clang::annotate("rust::box")]] unique_ptr;

// `rust::owns_args`: the class holds values of its type arguments and
// nothing else another sequence could observe, so its shadow is the tuple of
// their shadows (`oxidizer::composed_shadow`). Stateless arguments (an
// allocator, a comparator, a hasher) are plain data. Views (`span`,
// `string_view`) are not listed: they alias storage they do not own.
template <class _Tp, class _Alloc>
class [[clang::annotate("rust::owns_args")]] vector;
template <class _Tp, class _Allocator>
class [[clang::annotate("rust::owns_args")]] deque;
template <class _Tp, class _Alloc>
class [[clang::annotate("rust::owns_args")]] list;
template <class _Key, class _Tp, class _Compare, class _Allocator>
class [[clang::annotate("rust::owns_args")]] map;
template <class _Key, class _Tp, class _Compare, class _Allocator>
class [[clang::annotate("rust::owns_args")]] multimap;
template <class _Key, class _Compare, class _Allocator>
class [[clang::annotate("rust::owns_args")]] set;
template <class _Key, class _Compare, class _Allocator>
class [[clang::annotate("rust::owns_args")]] multiset;
template <class _Key, class _Tp, class _Hash, class _Pred, class _Alloc>
class [[clang::annotate("rust::owns_args")]] unordered_map;
template <class _Value, class _Hash, class _Pred, class _Alloc>
class [[clang::annotate("rust::owns_args")]] unordered_set;
template <class _Tp>
class [[clang::annotate("rust::owns_args")]] optional;
template <class _T1, class _T2>
struct [[clang::annotate("rust::owns_args")]] pair;
template <class... _Tp>
class [[clang::annotate("rust::owns_args")]] tuple;
template <class... _Types>
class [[clang::annotate("rust::owns_args")]] variant;
template <class _Tp, decltype(sizeof 0) _Size>
struct [[clang::annotate("rust::owns_args")]] array;

// The standard views alias storage they do not own. Clang infers
// `[[gsl::Pointer]]` for them in its own lifetime analysis, but libclang does
// not surface the inferred attribute, so it is stated here: a capture of one
// is the borrow it is (`oxidizer::borrowed_capture_type`), never plain data.
template <class _Tp>
class [[gsl::Pointer]] reference_wrapper;
template <class _CharT, class _Traits>
class [[gsl::Pointer]] basic_string_view;
template <class _Tp, decltype(sizeof 0) _Extent>
class [[gsl::Pointer]] span;
_LIBCPP_END_NAMESPACE_STD
#endif
#endif

#include "oxid_chrome_contracts.h"

#endif  // TOOLS_OXIDIZABLE_OXID_STD_CONTRACTS_H_
