/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# Envelopes of affine minorants

`clConv` forms the pointwise extended-real supremum of the real-valued
affine minorants of a function on a finite real coordinate space. The
envelope lies below the function, dominates each affine minorant, and
is monotone in the function being minorized. The envelope of the constant
`⊤` function is again constant `⊤`.
-/

@[expose] public section

/-- The affine envelope of an extended-real-valued function on a finite real coordinate
space is the pointwise supremum of the real affine functions it majorizes, coerced to `EReal`. -/
noncomputable def clConv (n : Nat) (f : (Fin n → Real) → EReal) : (Fin n → Real) → EReal :=
  fun x =>
    sSup
      ((fun h : AffineMap ℝ (Fin n → Real) Real => (h x : EReal)) ''
        {h : AffineMap ℝ (Fin n → Real) Real | ∀ y : Fin n → Real, (h y : EReal) ≤ f y})

/-- Evaluation of the affine envelope as the supremum of the values of all real affine
minorants at the given point, with the supremum taken in `EReal`. -/
theorem clConv_eq_sSup_affineMap_le (n : Nat) (f : (Fin n → Real) → EReal) :
    ∀ x : Fin n → Real,
      clConv n f x =
        sSup
          ((fun h : AffineMap ℝ (Fin n → Real) Real => (h x : EReal)) ''
            {h : AffineMap ℝ (Fin n → Real) Real | ∀ y : Fin n → Real, (h y : EReal) ≤ f y}) := by
  intro x
  rfl

/-- `clConv n f` is pointwise bounded above by `f`. -/
lemma clConv_le (n : Nat) (f : (Fin n → Real) → EReal) : clConv n f ≤ f := by
  classical
  intro x
  refine sSup_le ?_
  rintro y ⟨h, hh, rfl⟩
  exact hh x

/-- Any affine minorant of `f` is pointwise below `clConv n f`. -/
lemma affine_le_clConv (n : Nat) (f : (Fin n → Real) → EReal) (h : AffineMap ℝ (Fin n → Real) Real)
    (hh : ∀ y : Fin n → Real, (h y : EReal) ≤ f y) :
    ∀ x : Fin n → Real, (h x : EReal) ≤ clConv n f x := by
  classical
  intro x
  unfold clConv
  refine le_sSup ?_
  exact ⟨h, hh, rfl⟩

/-- `clConv` is monotone with respect to pointwise order. -/
lemma clConv_mono {n : Nat} {f₁ f₂ : (Fin n → Real) → EReal} (h : f₁ ≤ f₂) :
    clConv n f₁ ≤ clConv n f₂ := by
  classical
  intro x
  unfold clConv
  refine sSup_le ?_
  rintro y ⟨hAff, hhAff, rfl⟩
  have hhAff' : ∀ y, (hAff y : EReal) ≤ f₂ y := by
    intro y
    exact le_trans (hhAff y) (h y)
  exact affine_le_clConv (n := n) (f := f₂) hAff hhAff' x

/-- If `f` is identically `⊤`, then `clConv n f` is identically `⊤`. -/
lemma clConv_eq_const_top_of_forall_eq_top {n : Nat} (f : (Fin n → Real) → EReal)
    (hf : ∀ x : Fin n → Real, f x = ⊤) :
    clConv n f = fun _ : Fin n → Real => (⊤ : EReal) := by
  funext x
  refine (EReal.eq_top_iff_forall_lt _).2 fun y => ?_
  let h := AffineMap.const ℝ (Fin n → ℝ) (y + 1)
  have hh : ∀ z, (h z : EReal) ≤ f z := fun z => by simp [hf z]
  have hy : (y : EReal) < (h x : EReal) := by
    exact EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right y zero_lt_one)
  exact hy.trans_le (affine_le_clConv n f h hh x)
