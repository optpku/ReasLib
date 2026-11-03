/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.WLocalHull.Cardinality

/-!
# Cardinality of w-localization

If `κ` is an infinite cardinal at least as large as `#A`, then each finite-stage
algebra `stage A E` and the w-localization
`wLocalization A` all have cardinality at most `κ`.
-/

@[expose] public section

universe u

open scoped Cardinal

