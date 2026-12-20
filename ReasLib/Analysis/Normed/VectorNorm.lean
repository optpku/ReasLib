/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.Normed.Group.Seminorm

/-!
# Vector norms on real coordinate spaces

`IsVectorNorm` expresses the norm axioms for a real-valued function on finite
real coordinate vectors. A function satisfying these axioms can be bundled
as a real seminorm or as an additive group norm. `EquivalentVectorNorms`
expresses two-sided comparison by positive constants uniform over all vectors.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear
  Programming*, Chapter 1.
-/

@[expose] public section

variable {n : ℕ}

/-- A function on real coordinate vectors is a vector norm when it is nonnegative, vanishes
exactly at zero, is absolutely homogeneous, and satisfies the triangle inequality. -/
class IsVectorNorm (f : (Fin n → ℝ) → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  eq_zero_iff : ∀ x, f x = 0 ↔ x = 0
  smul_eq : ∀ (a : ℝ) (x : Fin n → ℝ), f (a • x) = |a| * f x
  add_le : ∀ x y : Fin n → ℝ, f (x + y) ≤ f x + f y

/-- A function is a vector norm exactly when it satisfies the four defining norm laws. -/
theorem isVectorNorm_iff (f : (Fin n → ℝ) → ℝ) :
    IsVectorNorm f ↔
      (∀ x, 0 ≤ f x) ∧
        (∀ x, f x = 0 ↔ x = 0) ∧
        (∀ (a : ℝ) (x : Fin n → ℝ), f (a • x) = |a| * f x) ∧
        ∀ x y : Fin n → ℝ, f (x + y) ≤ f x + f y := by
  constructor
  · intro hf
    exact ⟨hf.nonneg, hf.eq_zero_iff, hf.smul_eq, hf.add_le⟩
  · rintro ⟨hnonneg, hzero, hsmul, hadd⟩
    exact ⟨hnonneg, hzero, hsmul, hadd⟩

namespace IsVectorNorm

variable {f : (Fin n → ℝ) → ℝ}

/-- Any vector norm vanishes at the zero vector. -/
theorem map_zero (hf : IsVectorNorm f) : f 0 = 0 :=
  (hf.eq_zero_iff 0).2 rfl

/-- Any vector norm is invariant under negation. -/
theorem map_neg (hf : IsVectorNorm f) (x : Fin n → ℝ) : f (-x) = f x := by
  simpa using hf.smul_eq (-1) x

/-- A vector norm on `ℝ^n` defines a real seminorm. -/
noncomputable def toSeminorm (hf : IsVectorNorm f) : Seminorm ℝ (Fin n → ℝ) :=
  Seminorm.of f hf.add_le fun a x ↦ by
    simpa using hf.smul_eq a x

/-- Evaluating the bundled seminorm at a vector gives the original norm value. -/
@[simp] theorem toSeminorm_apply (hf : IsVectorNorm f) (x : Fin n → ℝ) :
    hf.toSeminorm x = f x :=
  rfl

/-- The induced seminorm vanishes exactly at the zero vector. -/
theorem toSeminorm_eq_zero_iff (hf : IsVectorNorm f) (x : Fin n → ℝ) :
    hf.toSeminorm x = 0 ↔ x = 0 :=
  hf.eq_zero_iff x

/-- A vector norm on `ℝ^n` defines an additive group norm. -/
noncomputable def toAddGroupNorm (hf : IsVectorNorm f) : AddGroupNorm (Fin n → ℝ) where
  toFun := f
  map_zero' := hf.map_zero
  add_le' := hf.add_le
  neg' := hf.map_neg
  eq_zero_of_map_eq_zero' x hx := (hf.eq_zero_iff x).1 hx

/-- Evaluating the bundled additive group norm at a vector gives the original norm value. -/
@[simp] theorem toAddGroupNorm_apply (hf : IsVectorNorm f) (x : Fin n → ℝ) :
    hf.toAddGroupNorm x = f x :=
  rfl

end IsVectorNorm

/-- Two real-valued functions on coordinate vectors are equivalent if their values are
uniformly bounded above and below by positive multiples of each other. -/
def EquivalentVectorNorms {n : ℕ} (normα normβ : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ μ₁ μ₂ : ℝ, 0 < μ₁ ∧ 0 < μ₂ ∧ ∀ x : Fin n → ℝ,
    μ₁ * normα x ≤ normβ x ∧ normβ x ≤ μ₂ * normα x

/-- Expands equivalence of two coordinate norm functions into uniform two-sided bounds
with strictly positive scaling constants. -/
@[simp] theorem equivalentVectorNorms_iff {n : ℕ} (normα normβ : (Fin n → ℝ) → ℝ) :
    EquivalentVectorNorms normα normβ ↔
      ∃ μ₁ μ₂ : ℝ, 0 < μ₁ ∧ 0 < μ₂ ∧ ∀ x : Fin n → ℝ,
        μ₁ * normα x ≤ normβ x ∧ normβ x ≤ μ₂ * normα x :=
  Iff.rfl
