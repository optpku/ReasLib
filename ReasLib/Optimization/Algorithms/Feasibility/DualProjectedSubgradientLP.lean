/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.NNReal.Defs

/-!
# Dual projected subgradient iteration for a linear program

At each nonnegative multiplier `λ`, a minimizing coordinate of `c + Aᵀ λ` selects a
simplex vertex `x`. The dual update adds the Euclidean-normalized residual `A x - b`
with step size `1 / √(k + 1)` and projects the result onto the nonnegative orthant.
The module defines the recursive multiplier and primal-vertex sequences and states
the admissibility condition on the coordinate selector.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 8.
-/

@[expose] public section

namespace DualProjectedSubgradientLP

open Matrix
open WithLp (toLp)

noncomputable section

variable {m n : ℕ}

/-- The LP score vector `v = c + Aᵀ λ` attached to a dual multiplier `λ`. -/
def scoreVector
    (A : Matrix (Fin m) (Fin n) ℝ) (c : Fin n → ℝ) (lam : Fin m → NNReal) : Fin n → ℝ :=
  c + Aᵀ *ᵥ fun i ↦ (lam i : ℝ)

/-- Evaluating `scoreVector A c lam` at `i` returns the `i`-th
coordinate of `c + Aᵀ λ`. -/
@[simp] theorem scoreVector_apply
    (A : Matrix (Fin m) (Fin n) ℝ) (c : Fin n → ℝ) (lam : Fin m → NNReal) (i : Fin n) :
    scoreVector A c lam i =
      c i + (Aᵀ *ᵥ fun j ↦ (lam j : ℝ)) i := by
  rfl

/-- The index selected by the supplied rule at the multiplier `λ`. -/
def selectedIndex
    (iSel : (Fin m → NNReal) → Fin n) (lam : Fin m → NNReal) : Fin n :=
  iSel lam

/-- The simplex vertex `e_i` selected by the supplied index rule at the multiplier `λ`. -/
def primalVertex
    (iSel : (Fin m → NNReal) → Fin n) (lam : Fin m → NNReal) : Fin n → ℝ :=
  Pi.single (selectedIndex iSel lam) 1

/-- The primal vertex chosen at `λ` is exactly the standard basis vector at the selected index. -/
@[simp] theorem primalVertex_eq
    (iSel : (Fin m → NNReal) → Fin n) (lam : Fin m → NNReal) :
    primalVertex iSel lam =
      Pi.single (selectedIndex iSel lam) 1 := by
  rfl

/-- The residual vector `A x - b`, viewed in Euclidean multiplier space `ℝ^m`. -/
def residualVector
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) : EuclideanSpace ℝ (Fin m) :=
  toLp 2 (A *ᵥ x - b)

/-- Evaluating `residualVector A b x` at `i` returns
`(A x - b)_i`. -/
@[simp] theorem residualVector_apply
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) (i : Fin m) :
    residualVector A b x i = (A *ᵥ x) i - b i := by
  rfl

/-- The coordinatewise nonnegative projection of the multiplier plus the Euclidean-normalized
residual, with stepsize `1 / √(k + 1)` at the selected simplex vertex. -/
def multiplierUpdate
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (iSel : (Fin m → NNReal) → Fin n) (k : ℕ) (lam : Fin m → NNReal) :
    Fin m → NNReal :=
  let x := primalVertex iSel lam
  fun i ↦
    Real.toNNReal
      ((lam i : ℝ) +
        (1 / Real.sqrt (((k + 1 : ℕ) : ℝ))) *
          (residualVector A b x i /
            ‖residualVector A b x‖))

/-- The dual projected subgradient multiplier sequence starts at `lam0` and updates by
`λ^{k+1} = [λ^k + (1 / √(k + 1)) (A x^k - b) / ‖A x^k - b‖₂]_+`,
where `x^k` is the simplex vertex selected by the supplied rule at `λ^k`. -/
def iterate
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (iSel : (Fin m → NNReal) → Fin n) (lam0 : Fin m → NNReal) : ℕ → Fin m → NNReal
  | 0 => lam0
  | k + 1 =>
      let lamk := iterate A b iSel lam0 k
      multiplierUpdate A b iSel k lamk

/-- The index selected by the supplied rule at iteration `k`. -/
def selectedIndexIterate
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (iSel : (Fin m → NNReal) → Fin n) (lam0 : Fin m → NNReal) (k : ℕ) : Fin n :=
  selectedIndex iSel
    (iterate A b iSel lam0 k)

/-- The primal iterate `x^k = e_{i_k}` associated to the current dual multiplier iterate. -/
def primalIterate
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (iSel : (Fin m → NNReal) → Fin n) (lam0 : Fin m → NNReal) (k : ℕ) : Fin n → ℝ :=
  primalVertex iSel
    (iterate A b iSel lam0 k)

/-- A minimizing-index rule is admissible when it always chooses a coordinate attaining the
minimum of the LP score vector `v = c + Aᵀ λ`. -/
def IsAdmissible
    (A : Matrix (Fin m) (Fin n) ℝ) (c : Fin n → ℝ)
    (iSel : (Fin m → NNReal) → Fin n) : Prop :=
  ∀ lam : Fin m → NNReal, ∀ j : Fin n,
    scoreVector A c lam
        (selectedIndex iSel lam) ≤
      scoreVector A c lam j

section

variable (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
variable (iSel : (Fin m → NNReal) → Fin n) (lam0 : Fin m → NNReal)

/-- The dual projected-subgradient multiplier sequence starts at the prescribed initial
multiplier. -/
@[simp] theorem iterate_zero :
    iterate A b iSel lam0 0 = lam0 := by
  rfl

/-- The selected index at step `k` is obtained by applying the supplied index rule to
`λ^k`. -/
@[simp] theorem selectedIndexIterate_eq (k : ℕ) :
    selectedIndexIterate A b iSel lam0 k = selectedIndex iSel (iterate A b iSel lam0 k) := by
  rfl

/-- The primal iterate `x^k` is the selected simplex vertex associated to `λ^k`. -/
@[simp] theorem primalIterate_eq (k : ℕ) :
    primalIterate A b iSel lam0 k = primalVertex iSel (iterate A b iSel lam0 k) := by
  rfl

/-- One step of the dual projected subgradient method updates the current multiplier by the
projected normalized residual step computed from the current selected simplex vertex. -/
theorem iterate_succ (k : ℕ) :
    iterate A b iSel lam0 (k + 1) =
      multiplierUpdate A b iSel k (iterate A b iSel lam0 k) := by
  simp [iterate]

/-- Under the admissibility condition, the selected index at iteration `k` minimizes the score
vector `v = c + Aᵀ λ^k`. -/
theorem selectedIndexIterate_minimizes
    (c : Fin n → ℝ) (h : IsAdmissible A c iSel) (k : ℕ)
    (j : Fin n) :
    scoreVector A c (iterate A b iSel lam0 k) (selectedIndexIterate A b iSel lam0 k) ≤
      scoreVector A c (iterate A b iSel lam0 k) j := by
  simpa using h (iterate A b iSel lam0 k) j

end

end

end DualProjectedSubgradientLP
