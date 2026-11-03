/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.TwoTerm.Determinant
import StacksCheckRecall

/-!
# Determinants of two-term complexes

Lemma 15.85.12 states that the determinant of a square presentation matrix annihilates the
corresponding two-term object in the derived category.

@stack 0G9L
-/

@[expose] public section

open CategoryTheory

universe u v

/- Lemma 15.85.12 (0G9L): if `K ∈ D(R)` is represented by a two-term complex
`Rⁿ → Rⁿ` with matrix `A`, then `det A : K ⟶ K` is zero. -/

@[stacks 0G9L "two-term matrix presentation"]
#check fun {R : Type u} [CommRing R] {n : Type v} [Fintype n] [DecidableEq n]
    (A : Matrix n n R) =>
  (CategoryTheory.DerivedCategory.TwoTermDeterminant.matrixCone A :
    CochainComplex (ModuleCat R) ℤ)
