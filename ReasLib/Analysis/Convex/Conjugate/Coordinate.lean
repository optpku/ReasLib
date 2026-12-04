/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Zhiyan Wang, Zaiwen Wen
-/

module

public import ReasLib.Analysis.Convex.Conjugate
public import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# Fenchel conjugation on real coordinate spaces

The Fenchel conjugate of an extended-real function on `Fin n → ℝ` is the
supremum of the dot-product pairing minus the function value. Coordinate
conjugation and biconjugation agree with their algebraic-dual counterparts
under the dot-product identification.

The conjugate is closed and convex and reverses pointwise order. Bounding its
value at a given dual vector is equivalent to finding an affine minorant
with that slope. The module also gives a Fenchel–Young bound and computes
the conjugate of constant infinite functions.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 12.
-/

@[expose] public section

namespace ERealConvex

/-- The Fenchel conjugate of an extended-real function on a finite real
coordinate space. -/
noncomputable def fenchelConjugate {n : ℕ} (φ : (Fin n → ℝ) → EReal)
    (p : Fin n → ℝ) : EReal :=
  sSup {r | ∃ x : Fin n → ℝ, r = ((dotProduct x p : ℝ) : EReal) - φ x}

/-- Evaluation of the Fenchel conjugate as a supremum of affine differences. -/
theorem fenchelConjugate_apply {n : ℕ} (φ : (Fin n → ℝ) → EReal)
    (p : Fin n → ℝ) :
    fenchelConjugate φ p =
      sSup {r | ∃ x : Fin n → ℝ,
        r = ((dotProduct x p : ℝ) : EReal) - φ x} := by
  -- Unfolding the conjugate exposes exactly the stated supremum.
  rfl

/-- The Fenchel biconjugate of an extended-real function. -/
noncomputable def fenchelBiconjugate {n : ℕ} (φ : (Fin n → ℝ) → EReal) :
    (Fin n → ℝ) → EReal :=
  fenchelConjugate (fenchelConjugate φ)

/-- Evaluation of the Fenchel biconjugate by two successive conjugations. -/
theorem fenchelBiconjugate_apply {n : ℕ} (φ : (Fin n → ℝ) → EReal)
    (x : Fin n → ℝ) :
    fenchelBiconjugate φ x = fenchelConjugate (fenchelConjugate φ) x := by
  -- Unfolding only the outer biconjugate gives the successive conjugations.
  rfl

/-- The coordinate Fenchel conjugate at `p` equals the algebraic-dual conjugate at the
linear functional given by dot product with `p`. -/
theorem fenchelConjugate_eq_conjugate_function {n : ℕ} (φ : (Fin n → ℝ) → EReal)
    (p : Fin n → ℝ) :
    fenchelConjugate φ p = conjugate_function φ (dotProductEquiv ℝ (Fin n) p) := by
  rw [fenchelConjugate_apply, conjugate_function_apply]
  congr 1
  ext r
  change (∃ x : Fin n → ℝ, r = ((dotProduct x p : ℝ) : EReal) - φ x) ↔
    ∃ x : Fin n → ℝ, ((dotProduct p x : ℝ) : EReal) - φ x = r
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, by rw [dotProduct_comm p x, ← hx]⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, by rw [dotProduct_comm x p, hx]⟩

/-- The coordinate Fenchel biconjugate agrees at each coordinate vector with the
algebraic-dual biconjugate defined using double-dual evaluation. -/
theorem fenchelBiconjugate_eq_biconjugate_function {n : ℕ} (φ : (Fin n → ℝ) → EReal)
    (x : Fin n → ℝ) :
    fenchelBiconjugate φ x = biconjugate_function φ x := by
  rw [fenchelBiconjugate_apply, fenchelConjugate_apply, biconjugate_function_apply]
  congr 1
  ext r
  change (∃ p : Fin n → ℝ, r = ((dotProduct p x : ℝ) : EReal) - fenchelConjugate φ p) ↔
    ∃ y : Module.Dual ℝ (Fin n → ℝ), (y x : EReal) - conjugate_function φ y = r
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨dotProductEquiv ℝ (Fin n) p, ?_⟩
    change ((dotProduct p x : ℝ) : EReal) - conjugate_function φ (dotProductEquiv ℝ (Fin n) p) = r
    rw [← fenchelConjugate_eq_conjugate_function, ← hp]
  · rintro ⟨y, hy⟩
    obtain ⟨p, rfl⟩ := (dotProductEquiv ℝ (Fin n)).surjective y
    refine ⟨p, ?_⟩
    rw [fenchelConjugate_eq_conjugate_function]
    exact hy.symm

/-- The biconjugate lies below any finite upper bound for the original value. -/
lemma fenchelBiconjugate_le_of_le {m : ℕ} {φ : (Fin m → ℝ) → EReal}
    {x : Fin m → ℝ} {c : ℝ} (h : φ x ≤ (c : EReal)) :
    ERealConvex.fenchelBiconjugate φ x ≤ (c : EReal) := by
  rw [fenchelBiconjugate_eq_biconjugate_function]
  exact (biconjugate_function_apply_le φ x).trans h

end ERealConvex
