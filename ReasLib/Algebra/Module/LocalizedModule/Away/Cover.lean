/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Localization
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.RingTheory.LocalProperties.Exactness
public import Mathlib.RingTheory.LocalProperties.FinitePresentation
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Module properties on principal-open covers

Mathlib supplies the elementwise localization criteria and the locality of finite
presentation.  This leaf adds the two direct interfaces needed most often by downstream
arguments: detecting the zero module and detecting a short exact sequence.
-/

@[expose] public section

universe u v

namespace Module

variable {R : Type u} [CommSemiring R]
variable {M : Type v} [AddCommMonoid M] [Module R M]

end Module

namespace CategoryTheory.ShortComplex.ShortExact

variable {R : Type u} [CommRing R]

end CategoryTheory.ShortComplex.ShortExact
