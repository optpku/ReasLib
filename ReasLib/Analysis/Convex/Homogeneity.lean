/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yijie Wang, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.Data.EReal.Operations
public import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Set
import Mathlib.Tactic.FieldSimp

/-!
# Positive homogeneity and scaling of sublevels

A function is positively homogeneous of degree `p` on a set when the set
is invariant under nonnegative scaling and the function scales by the
`p`-th power of the scalar. The module also treats extended-real functions
on finite real coordinate spaces using strictly positive scalars. For
`p > 0`, the sublevel at a positive height `α` is the dilation of the
sublevel at `β > 0` by `(α / β)^(1 / p)`.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 15.
-/

@[expose] public section

universe u v

variable {E : Type u} {F : Type v} [SMul NNReal E] [SMul ℝ F]

/-- A function `f` is positively homogeneous of real degree `p` on `s` when `s` is closed under
nonnegative scalar multiplication and scaling an input in `s` by `τ : NNReal` scales its value
by `Real.rpow (τ : ℝ) p`. -/
structure IsPositivelyHomogeneousOn (p : ℝ) (s : Set E) (f : E → F) : Prop where
  /-- A positively homogeneous function has a domain closed under nonnegative scalar
  multiplication. -/
  smul_mem {x : E} (hx : x ∈ s) (τ : NNReal) : τ • x ∈ s
  /-- A positively homogeneous function satisfies the prescribed nonnegative scaling identity on
  its domain. -/
  map_smul {x : E} (hx : x ∈ s) (τ : NNReal) :
    f (τ • x) = Real.rpow (τ : ℝ) p • f x

namespace IsPositivelyHomogeneousOn

variable {p : ℝ} {s : Set E} {f : E → F}

/-- The domain `s` of a positively homogeneous function as a subaction of the nonnegative real
scalars. -/
def toSubMulAction (h : IsPositivelyHomogeneousOn p s f) : SubMulAction NNReal E where
  carrier := s
  smul_mem' := fun τ _ hx ↦ h.smul_mem hx τ

/-- Membership in the subaction of a positively homogeneous function's domain is membership in the
original set `s`. -/
@[simp] theorem mem_toSubMulAction (h : IsPositivelyHomogeneousOn p s f) {x : E} :
    x ∈ h.toSubMulAction ↔ x ∈ s :=
  Iff.rfl

end IsPositivelyHomogeneousOn

open scoped Pointwise

/-- An extended-real function on finite real coordinate space is positively homogeneous of real
degree `p` if scaling any vector by a strictly positive real `t` multiplies its value by `Real.rpow t p`. -/
def PositivelyHomogeneousOfDegree {n : ℕ} (p : ℝ) (f : (Fin n → ℝ) → EReal) : Prop :=
  ∀ x : Fin n → ℝ, ∀ t : ℝ, 0 < t → f (t • x) = ((Real.rpow t p : ℝ) : EReal) * f x

/-- For a positively homogeneous function of degree `p > 0`, its sublevel at a positive
real `αr` is its sublevel at a positive real `βr` scaled by `(αr / βr) ^ (1 / p)`. -/
lemma sublevel_eq_smul_sublevel_of_posHomogeneous {n : ℕ} {p : ℝ} {f : (Fin n → ℝ) → EReal}
    (hp : 0 < p) (hf_hom : PositivelyHomogeneousOfDegree (n := n) p f) {αr βr : ℝ}
    (hα : 0 < αr) (hβ : 0 < βr) :
    let t : ℝ := Real.rpow (αr / βr) (1 / p)
    {x | f x ≤ (αr : EReal)} = t • {x | f x ≤ (βr : EReal)} := by
  classical
  set t : ℝ := Real.rpow (αr / βr) (1 / p)
  have htpos : 0 < t := Real.rpow_pos_of_pos (div_pos hα hβ) (1 / p)
  have htpos' : 0 ≤ t := le_of_lt htpos
  have hpne : p ≠ 0 := ne_of_gt hp
  have htpow : Real.rpow t p = αr / βr := by
    have hnonneg : 0 ≤ αr / βr := le_of_lt (div_pos hα hβ)
    simpa [t, one_div] using (Real.rpow_inv_rpow (x := αr / βr) (y := p) hnonneg hpne)
  have htinv_pow : Real.rpow t⁻¹ p = βr / αr := by
    calc
      Real.rpow t⁻¹ p = (Real.rpow t p)⁻¹ := by
        simpa using (Real.inv_rpow (x := t) htpos' p)
      _ = (αr / βr)⁻¹ := by rw [htpow]
      _ = βr / αr := by
        field_simp [ne_of_gt hα, ne_of_gt hβ]
  ext x
  constructor
  · intro hx
    refine ⟨(t⁻¹) • x, ?_, ?_⟩
    · have hhom :
        f (t⁻¹ • x) = ((Real.rpow t⁻¹ p : ℝ) : EReal) * f x :=
        hf_hom x t⁻¹ (inv_pos.mpr htpos)
      have hx' : f x ≤ (αr : EReal) := by simpa using hx
      have hmul :
          ((Real.rpow t⁻¹ p : ℝ) : EReal) * f x ≤
            ((Real.rpow t⁻¹ p : ℝ) : EReal) * (αr : EReal) := by
        refine mul_le_mul_of_nonneg_left hx' ?_
        exact_mod_cast (le_of_lt (Real.rpow_pos_of_pos (inv_pos.mpr htpos) p))
      have hmul' : ((Real.rpow t⁻¹ p : ℝ) : EReal) * (αr : EReal) = (βr : EReal) := by
        have hrat : (Real.rpow t⁻¹ p) * αr = βr := by
          calc
            Real.rpow t⁻¹ p * αr = (βr / αr) * αr := by rw [htinv_pow]
            _ = βr := by field_simp [ne_of_gt hα]
        simpa [EReal.coe_mul] using congrArg (fun r : ℝ => (r : EReal)) hrat
      have : f (t⁻¹ • x) ≤ (βr : EReal) := by
        calc
          f (t⁻¹ • x) = ((Real.rpow t⁻¹ p : ℝ) : EReal) * f x := hhom
          _ ≤ ((Real.rpow t⁻¹ p : ℝ) : EReal) * (αr : EReal) := hmul
          _ = (βr : EReal) := hmul'
      exact this
    · have htne : t ≠ 0 := ne_of_gt htpos
      calc
        t • (t⁻¹ • x) = (t * t⁻¹) • x := by simp [smul_smul]
        _ = (1 : ℝ) • x := by simp [htne]
        _ = x := by simp
  · rintro ⟨y, hy, rfl⟩
    have hhom : f (t • y) = ((Real.rpow t p : ℝ) : EReal) * f y :=
      hf_hom y t htpos
    have hy' : f y ≤ (βr : EReal) := by simpa using hy
    have hmul :
        ((Real.rpow t p : ℝ) : EReal) * f y ≤
          ((Real.rpow t p : ℝ) : EReal) * (βr : EReal) := by
      refine mul_le_mul_of_nonneg_left hy' ?_
      exact_mod_cast (le_of_lt (Real.rpow_pos_of_pos htpos p))
    have hmul' : ((Real.rpow t p : ℝ) : EReal) * (βr : EReal) = (αr : EReal) := by
      have hrat : (Real.rpow t p) * βr = αr := by
        calc
          Real.rpow t p * βr = (αr / βr) * βr := by rw [htpow]
          _ = αr := by field_simp [ne_of_gt hβ]
      simpa [EReal.coe_mul] using congrArg (fun r : ℝ => (r : EReal)) hrat
    calc
      f (t • y) = ((Real.rpow t p : ℝ) : EReal) * f y := hhom
      _ ≤ ((Real.rpow t p : ℝ) : EReal) * (βr : EReal) := hmul
      _ = (αr : EReal) := hmul'
