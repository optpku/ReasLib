/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.LinearAlgebra.LinearMap.CoefficientIdeal
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 77.8.3

If `u : M →ₗ[A] N` is an `A`-module map and `N` is projective, there is an ideal
`I ⊆ A` such that for every ring map `φ : A → B`, `u ⊗ 1 : M ⊗[A] B → N ⊗[A] B`
is zero iff `φ(I) = 0`. The witnessing ideal is `LinearMap.coefficientIdeal`.
-/

universe uR uM uN uS

/- Lemma 77.8.3 -/

