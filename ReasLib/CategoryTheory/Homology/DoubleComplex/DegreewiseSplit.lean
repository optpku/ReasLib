/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Homology.DoubleComplex.Additive
public import ReasLib.CategoryTheory.Homology.DoubleComplex.Antidiagonal
public import ReasLib.CategoryTheory.Homology.DoubleComplex.TotalHomotopy.Flip
public import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
public import Mathlib.CategoryTheory.Limits.Shapes.Countable

/-!
# Degreewise split short complexes of double complexes

Degreewise splittings in either direction assemble on antidiagonals to splittings of the short
complex of total complexes.  The induced connecting maps agree with totalization and the
corresponding total-shift comparison.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape HomologicalComplex

noncomputable section

universe v u

namespace HomologicalComplex₂.DegreewiseSplit

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableCoproducts C]
variable (S : ShortComplex (HomologicalComplex₂ C (up ℤ) (up ℤ)))

section FirstDirection

variable (σ : ∀ p : ℤ, (S.map (eval (CochainComplex C ℤ) (up ℤ) p)).Splitting)

/-- The antidiagonal retraction assembled from splittings in the first direction. -/
noncomputable def retraction₁ (n : ℤ) :
    (S.X₂.total (up ℤ)).X n ⟶ (S.X₁.total (up ℤ)).X n :=
  antidiagonalMap (fun p q ↦ ((σ p).r).f q) n

/-- The antidiagonal section assembled from splittings in the first direction. -/
noncomputable def section₁ (n : ℤ) :
    (S.X₃.total (up ℤ)).X n ⟶ (S.X₂.total (up ℤ)).X n :=
  antidiagonalMap (fun p q ↦ ((σ p).s).f q) n

end FirstDirection

section SecondDirection

end SecondDirection

end HomologicalComplex₂.DegreewiseSplit
