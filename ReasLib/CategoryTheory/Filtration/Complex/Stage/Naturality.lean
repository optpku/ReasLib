/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.Functors
public import ReasLib.CategoryTheory.Filtration.HomologicalComplex.Stage.Naturality

/-!
# Natural transformations between filtration stages of cochain complexes

This is the cochain-complex facade for the shape-independent natural transformations in
`HomologicalComplex.Filtered.Stage`.  It lets downstream constructions use the familiar
`FilteredComplex` namespace while keeping the neutral homological-complex layer as the data owner.
Stacks 012L defines the input filtered complexes; the naturality and composition laws below are
auxiliary categorical constructions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory.FilteredComplex.Stage

variable {A : Type u} [Category.{v} A] [HasZeroMorphisms A]

/-- The natural comparison from the `q`-th filtration-stage complex to the `p`-th one for
`p ≤ q`. -/
abbrev comparisonNatTrans {p q : ℤ} (hpq : p ≤ q) :
    (functor (𝒜 := A) q) ⟶ functor p :=
  HomologicalComplex.Filtered.Stage.comparisonNatTrans
    (c := ComplexShape.up ℤ) hpq

/-- A component of `comparisonNatTrans` is the canonical comparison of stage complexes. -/
@[simp]
theorem comparisonNatTrans_app {p q : ℤ} (hpq : p ≤ q) (K : FilteredComplex A) :
    (comparisonNatTrans hpq).app K = K.stageComparison hpq := rfl

/-- The natural inclusion of the `p`-th filtration-stage complex into the underlying cochain
complex. -/
abbrev inclusionNatTrans (p : ℤ) :
    (functor (𝒜 := A) p) ⟶ FilteredComplex.underlyingFunctor :=
  HomologicalComplex.Filtered.Stage.inclusionNatTrans
    (c := ComplexShape.up ℤ) p

/-- A component of `inclusionNatTrans` is the canonical stage inclusion. -/
@[simp]
theorem inclusionNatTrans_app (p : ℤ) (K : FilteredComplex A) :
    (inclusionNatTrans p).app K = K.stageInclusion p := rfl

end CategoryTheory.FilteredComplex.Stage
