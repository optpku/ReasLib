/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.EReal.Operations
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import ReasLib.Analysis.Convex.Homogeneity
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Quadratic forms in real coordinates

The function `quadraticHalfLinear` sends `x` to half the dot product
of `x` with `Q x`, viewed as an extended real. For a dot-product
symmetric linear map `Q`, translating the argument introduces a
linear term and a constant.

The matrix formula agrees with the formula for its associated linear
map and is positively homogeneous of degree two.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Chapter 3.
-/

@[expose] public section

open scoped Matrix

/-- The quadratic extended-real function associated to a linear map `Q` on `ℝ^n`,
`x ↦ (1/2) * ⟪x, Q x⟫`. Here the inner product is written as the dot product `⬝ᵥ` on
coordinates `x : Fin n → ℝ`. -/
noncomputable def quadraticHalfLinear (n : Nat)
    (Q : (Fin n → Real) →ₗ[ℝ] (Fin n → Real)) : (Fin n → Real) → EReal :=
  fun x => (((1 / 2 : Real) * (x ⬝ᵥ Q x) : Real) : EReal)

/-- Translation identity for the quadratic term when `Q` is symmetric with respect to the dot
product. This is the algebraic step used to rewrite a quadratic form in `x` in terms of `x-a`,
plus a linear term and a constant. -/
lemma quadraticHalfLinear_translate_of_dotProduct_symmetric {n : Nat}
    (Q : (Fin n → Real) →ₗ[ℝ] (Fin n → Real))
    (hQsymm : ∀ x y : Fin n → Real, (Q x) ⬝ᵥ y = x ⬝ᵥ Q y) :
    ∀ a x : Fin n → Real,
      quadraticHalfLinear n Q x =
        quadraticHalfLinear n Q (x - a) + ((x ⬝ᵥ Q a : Real) : EReal) +
          (((-(1 / 2 : Real)) * (a ⬝ᵥ Q a) : Real) : EReal) := by
  classical
  intro a x
  -- Work in `Real`, then coerce to `EReal`.
  have hax : (a ⬝ᵥ Q x : Real) = (x ⬝ᵥ Q a : Real) := by
    calc
      (a ⬝ᵥ Q x : Real) = (Q x ⬝ᵥ a : Real) := by simp [dotProduct_comm]
      _ = (x ⬝ᵥ Q a : Real) := by simpa using (hQsymm x a)
  have h_expand :
      (x - a) ⬝ᵥ Q (x - a) =
        (x ⬝ᵥ Q x : Real) - 2 * (x ⬝ᵥ Q a : Real) + (a ⬝ᵥ Q a : Real) := by
    calc
      (x - a) ⬝ᵥ Q (x - a) =
          (x ⬝ᵥ Q x : Real) - (x ⬝ᵥ Q a : Real) - (a ⬝ᵥ Q x : Real) + (a ⬝ᵥ Q a : Real) := by
            simp [sub_eq_add_neg, add_dotProduct, dotProduct_add, map_add, map_neg, add_assoc,
              add_comm, add_left_comm]
      _ = (x ⬝ᵥ Q x : Real) - 2 * (x ⬝ᵥ Q a : Real) + (a ⬝ᵥ Q a : Real) := by
            nlinarith [hax]
  have hreal :
      (1 / 2 : Real) * (x ⬝ᵥ Q x : Real) =
        (1 / 2 : Real) * ((x - a) ⬝ᵥ Q (x - a) : Real) + (x ⬝ᵥ Q a : Real) +
          (-(1 / 2 : Real)) * (a ⬝ᵥ Q a : Real) := by
    -- Substitute the expansion and simplify.
    rw [h_expand]
    ring
  -- Coerce the real identity into `EReal` and rewrite `quadraticHalfLinear`.
  have hE : (((1 / 2 : Real) * (x ⬝ᵥ Q x) : Real) : EReal) =
      (((1 / 2 : Real) * ((x - a) ⬝ᵥ Q (x - a)) : Real) : EReal) + ((x ⬝ᵥ Q a : Real) : EReal) +
        (((-(1 / 2 : Real)) * (a ⬝ᵥ Q a) : Real) : EReal) := by
    exact_mod_cast hreal
  -- Finish by unfolding `quadraticHalfLinear`.
  simpa [quadraticHalfLinear, add_assoc, add_left_comm, add_comm] using hE

/-- Translation identity for the shifted argument: rewrite `quadraticHalfLinear n Q (x - a)` in
terms of `quadraticHalfLinear n Q x`, plus a linear term and a constant, assuming dot-product
symmetry of `Q`. -/
lemma quadraticHalfLinear_translate_sub_of_dotProduct_symmetric {n : Nat}
    (Q : (Fin n → Real) →ₗ[ℝ] (Fin n → Real))
    (hQsymm : ∀ x y : Fin n → Real, (Q x) ⬝ᵥ y = x ⬝ᵥ Q y) :
    ∀ a x : Fin n → Real,
      quadraticHalfLinear n Q (x - a) =
        quadraticHalfLinear n Q x + ((x ⬝ᵥ (-Q a) : Real) : EReal) +
          (((1 / 2 : Real) * (a ⬝ᵥ Q a) : Real) : EReal) := by
  classical
  intro a x
  -- Work in `Real`, then coerce to `EReal`.
  have hax : (a ⬝ᵥ Q x : Real) = (x ⬝ᵥ Q a : Real) := by
    calc
      (a ⬝ᵥ Q x : Real) = (Q x ⬝ᵥ a : Real) := by simp [dotProduct_comm]
      _ = (x ⬝ᵥ Q a : Real) := by simpa using (hQsymm x a)
  have h_expand :
      (x - a) ⬝ᵥ Q (x - a) =
        (x ⬝ᵥ Q x : Real) - 2 * (x ⬝ᵥ Q a : Real) + (a ⬝ᵥ Q a : Real) := by
    calc
      (x - a) ⬝ᵥ Q (x - a) =
          (x ⬝ᵥ Q x : Real) - (x ⬝ᵥ Q a : Real) - (a ⬝ᵥ Q x : Real) + (a ⬝ᵥ Q a : Real) := by
            simp [sub_eq_add_neg, add_dotProduct, dotProduct_add, map_add, map_neg, add_assoc,
              add_comm, add_left_comm]
      _ = (x ⬝ᵥ Q x : Real) - 2 * (x ⬝ᵥ Q a : Real) + (a ⬝ᵥ Q a : Real) := by
            nlinarith [hax]
  have hreal :
      (1 / 2 : Real) * ((x - a) ⬝ᵥ Q (x - a) : Real) =
        (1 / 2 : Real) * (x ⬝ᵥ Q x : Real) - (x ⬝ᵥ Q a : Real) +
          (1 / 2 : Real) * (a ⬝ᵥ Q a : Real) := by
    rw [h_expand]
    ring
  have hE :
      (((1 / 2 : Real) * ((x - a) ⬝ᵥ Q (x - a)) : Real) : EReal) =
        (((1 / 2 : Real) * (x ⬝ᵥ Q x) : Real) : EReal) + ((x ⬝ᵥ (-Q a) : Real) : EReal) +
          (((1 / 2 : Real) * (a ⬝ᵥ Q a) : Real) : EReal) := by
    -- Coerce the real identity into `EReal` and rewrite `-(x ⬝ᵥ Q a)` as `x ⬝ᵥ (-Q a)`.
    have hxneg : (x ⬝ᵥ (-Q a) : Real) = -(x ⬝ᵥ Q a : Real) := by
      simp [dotProduct]
    have hE' :
        (((1 / 2 : Real) * ((x - a) ⬝ᵥ Q (x - a)) : Real) : EReal) =
          (((1 / 2 : Real) * (x ⬝ᵥ Q x) : Real) : EReal) + ((-(x ⬝ᵥ Q a) : Real) : EReal) +
            (((1 / 2 : Real) * (a ⬝ᵥ Q a) : Real) : EReal) := by
      exact_mod_cast hreal
    simpa [hxneg, add_assoc, add_left_comm, add_comm] using hE'
  simpa [quadraticHalfLinear, add_assoc, add_left_comm, add_comm] using hE

/-- Rewrite the quadratic form using `quadraticHalfLinear` and `Matrix.toLin'`. -/

lemma Matrix.quadraticHalf_eq_quadraticHalfLinear {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    (fun x ↦ (((1 / 2 : ℝ) * (x ⬝ᵥ (Q.mulVec x))) : EReal)) =
      quadraticHalfLinear n (Matrix.toLin' Q) := by
  funext x
  simp [quadraticHalfLinear]

/-- The quadratic form is positively homogeneous of degree `2`. -/

lemma Matrix.quadraticHalf_posHomogeneous {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    PositivelyHomogeneousOfDegree (n := n) 2
      (fun x ↦ (((1 / 2 : ℝ) * (x ⬝ᵥ (Q.mulVec x))) : EReal)) := by
  intro x t ht
  have hdot :
      (t • x) ⬝ᵥ Q.mulVec (t • x) = t ^ 2 * (x ⬝ᵥ Q.mulVec x) := by
    calc
      (t • x) ⬝ᵥ Q.mulVec (t • x) = t • (x ⬝ᵥ Q.mulVec (t • x)) := by
        simp [smul_dotProduct]
      _ = t • (x ⬝ᵥ t • Q.mulVec x) := by
        simp [Matrix.mulVec_smul]
      _ = t • (t • (x ⬝ᵥ Q.mulVec x)) := by
        simp [dotProduct_smul]
      _ = t ^ 2 * (x ⬝ᵥ Q.mulVec x) := by
        simp [smul_eq_mul, pow_two, mul_assoc]
  have hreal :
      (1 / 2 : ℝ) * ((t • x) ⬝ᵥ Q.mulVec (t • x)) =
        Real.rpow t 2 * ((1 / 2 : ℝ) * (x ⬝ᵥ Q.mulVec x)) := by
    calc
      (1 / 2 : ℝ) * ((t • x) ⬝ᵥ Q.mulVec (t • x)) =
          (1 / 2 : ℝ) * (t ^ 2 * (x ⬝ᵥ Q.mulVec x)) := by
            simp [hdot]
      _ = Real.rpow t 2 * ((1 / 2 : ℝ) * (x ⬝ᵥ Q.mulVec x)) := by
            calc
              (1 / 2 : ℝ) * (t ^ 2 * (x ⬝ᵥ Q.mulVec x)) =
                  t ^ 2 * ((1 / 2 : ℝ) * (x ⬝ᵥ Q.mulVec x)) := by
                    simp [mul_assoc, mul_left_comm, mul_comm]
              _ = Real.rpow t 2 * ((1 / 2 : ℝ) * (x ⬝ᵥ Q.mulVec x)) := by
                    simp
  have hreal' :
      (((1 / 2 : ℝ) * ((t • x) ⬝ᵥ Q.mulVec (t • x)) : ℝ) : EReal) =
        (((Real.rpow t 2) * ((1 / 2 : ℝ) * (x ⬝ᵥ Q.mulVec x)) : ℝ) : EReal) := by
    exact_mod_cast hreal
  calc
    (((1 / 2 : ℝ) * ((t • x) ⬝ᵥ Q.mulVec (t • x)) : ℝ) : EReal) =
        (((Real.rpow t 2) * ((1 / 2 : ℝ) * (x ⬝ᵥ Q.mulVec x)) : ℝ) : EReal) := hreal'
    _ =
        ((Real.rpow t 2 : ℝ) : EReal) *
          (((1 / 2 : ℝ) * (x ⬝ᵥ Q.mulVec x) : ℝ) : EReal) := by
        simp [EReal.coe_mul]
