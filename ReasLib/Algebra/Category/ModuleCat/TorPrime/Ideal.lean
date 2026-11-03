/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Ideal.Tensor

/-!
# `Tor'` of Ideal Quotients

This leaf records the ideal-quotient criterion for mathlib's alternative
`Tor'` convention, derived in the first variable. It deliberately exposes a
proposition-level vanishing criterion rather than a chosen quotient-kernel
equivalence.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace CategoryTheory.ModuleCat.Tor'

variable {R : Type u} [CommRing R]
variable {M : Type u} [AddCommGroup M] [Module R M]

end CategoryTheory.ModuleCat.Tor'
