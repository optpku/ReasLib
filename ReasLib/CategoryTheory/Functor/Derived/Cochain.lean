/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Cochain functors valued in a derived category

This file owns the variance-neutral construction obtained by applying an additive functor
termwise to cochain complexes and then localizing the target. Left- and right-derived APIs build
their universal properties on this common datum.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe uA vA uB vB wB

namespace CategoryTheory.Functor.Derived.Cochain

variable {A : Type uA} {B : Type uB}
variable [Category.{vA} A] [Preadditive A]
variable [Category.{vB} B] [Abelian B] [HasDerivedCategory.{wB} B]

/-- Apply an additive functor termwise to cochain complexes, then localize the target. -/
@[stacks 05TH "cochain-level derived localization"]
abbrev toDerived (F : A ⥤ B) [F.Additive] :
    CochainComplex A ℤ ⥤ DerivedCategory B :=
  F.mapHomologicalComplex (up ℤ) ⋙
    (DerivedCategory.Q : CochainComplex B ℤ ⥤ DerivedCategory B)

end CategoryTheory.Functor.Derived.Cochain
