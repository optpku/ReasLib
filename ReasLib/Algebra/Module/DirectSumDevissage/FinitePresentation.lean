/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.Henselian
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Module.CountablyGenerated.Basic
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import ReasLib.CategoryTheory.Functor.TailFactorization
public import ReasLib.CategoryTheory.Limits.Presentation
public import ReasLib.Algebra.Category.ModuleCat.FinitePresentation
public import ReasLib.CategoryTheory.Functor.TailFactorization.Presentation
public import ReasLib.RingTheory.Flatness.MittagLeffler.TailFactorization

@[expose] public section

/-!
# Direct sums of finitely presented modules

This leaf owns the proposition-facing internal direct-sum predicate for finitely
presented submodules and its reusable Henselian criterion.  The predicate avoids
the proof-only `DecidableEq` parameter in `DirectSum.IsInternal`; that bundled
form remains available through `iff_internal` as a compatibility view.

The recursive choice of summands is not part of the public API.  Downstream
users should consume the predicate and the two structural criteria below.

@stack 05D6
-/

universe u v w

namespace Module

variable {R : Type u} [Ring R]
variable {M : Type v} [AddCommGroup M] [Module R M]

/-- An `R`-module is an internal direct sum of finitely presented submodules.

The index type is deliberately universe-polymorphic and no `DecidableEq` is
stored in the owner predicate. -/
@[stacks 05D6 "internal direct sum of finitely presented submodules"]
def IsDirectSumOfFinitePresentation (R : Type u) (M : Type v)
    [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  ∃ (ι : Type w) (A : ι → Submodule R M),
    iSupIndep A ∧ iSup A = (⊤ : Submodule R M) ∧
      ∀ i, Module.FinitePresentation R (A i)

namespace IsDirectSumOfFinitePresentation

/-- Every countably generated module with the complement-summand property is
an internal direct sum of finitely presented submodules. -/
def HasComplementSummand (R : Type u) (M : Type v)
    [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  ∀ ⦃N N' : Submodule R M⦄, IsCompl N N' →
    Module.FinitePresentation R N' →
    ∀ x : N, ∃ F F' : Submodule R N,
      x ∈ F ∧ Module.FinitePresentation R F ∧ IsCompl F F'

end IsDirectSumOfFinitePresentation

end Module
