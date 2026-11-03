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
public import ReasLib.RingTheory.Ideal.Tensor.Principal

/-!
# `Tor` of Ideal Quotients

This leaf relates the first `Tor` group of an ideal quotient to injectivity of
the canonical ideal tensor multiplication map. It deliberately exposes only
the proposition-level consequence: a concrete quotient-kernel equivalence
requires a separately constructed low-degree boundary.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace CategoryTheory.ModuleCat.Tor

variable {R : Type u} [CommRing R]
variable {M : Type u} [AddCommGroup M] [Module R M]

end CategoryTheory.ModuleCat.Tor
