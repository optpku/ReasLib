/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.MetricSpace.LocalDifference
public import ReasLib.Analysis.Matrix.FrobeniusOperatorNorm
public import Mathlib.LinearAlgebra.Matrix.PosDef
import ReasLib.Analysis.Matrix.NeumannSeries
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local perturbation estimates for matrices

A local bound on the max-entry difference from a fixed base point gives
an operator-norm bound with a dimension-dependent factor. Expanding
`Bᵀ B - Aᵀ A` into two products, each containing `B - A`, transfers a
local difference estimate to the Gram field.

For a locally controlled matrix field that is positive definite near
the base point, the inverses have a uniform operator-norm bound on a
smaller neighborhood and satisfy a first-order max-entry estimate.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming* (2006), Chapter 7.
-/

public section

noncomputable section

namespace Matrix

variable {X : Type*} [NormedAddCommGroup X] {m n : ℕ}

/-- A local max-entry estimate gives a local spectral estimate on the same ball after
scaling the slope by the maximum of `sqrt (m n)` and one. -/
theorem exists_localL2OpNorm_difference_le
    {F : X → Matrix (Fin m) (Fin n) ℝ} {xStar : X}
    (hF : open scoped Matrix.Norms.Elementwise in LocalDifferenceEstimateAt F xStar) :
    ∃ δ : {δ : ℝ // 0 < δ}, ∃ c : {c : ℝ // 0 < c},
      ∀ x : X,
        x ∈ Metric.ball xStar δ.1 →
          matrixL2OperatorNorm (F x - F xStar) ≤ c.1 * ‖x - xStar‖ := by
  rcases hF with ⟨δ, c, hF⟩
  let κ : ℝ := max (Real.sqrt ((m * n : ℕ) : ℝ)) 1
  have hκ_pos : 0 < κ := by
    dsimp [κ]
    exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨δ, ⟨κ * c.1, mul_pos hκ_pos c.2⟩, ?_⟩
  intro x hx
  calc
    matrixL2OperatorNorm (F x - F xStar)
        ≤ Real.sqrt ((m * n : ℕ) : ℝ) * matrixMaxEntryNorm (F x - F xStar) := by
          exact
            matrixL2OperatorNorm_le_sqrt_mul_matrixMaxEntryNorm (F x - F xStar)
    _ ≤ κ * matrixMaxEntryNorm (F x - F xStar) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _)
        (open scoped Matrix.Norms.Elementwise in norm_nonneg (F x - F xStar))
    _ ≤ κ * (c.1 * ‖x - xStar‖) :=
      mul_le_mul_of_nonneg_left (hF x hx) hκ_pos.le
    _ = (κ * c.1) * ‖x - xStar‖ := by
          ring

/-- The difference of two Gram matrices is a sum of two products, each containing
the original matrix perturbation. -/
private theorem gram_sub_gram_eq
    (B A : Matrix (Fin m) (Fin n) ℝ) :
    B.transpose * B - A.transpose * A =
      B.transpose * (B - A) +
        (B - A).transpose * A := by
  -- Split the Gram difference at the mixed term `Bᵀ * A`.
  calc
    B.transpose * B - A.transpose * A
        = (B.transpose * B - B.transpose * A) +
            (B.transpose * A - A.transpose * A) := by
              abel
    _ = B.transpose * (B - A) +
          (B.transpose - A.transpose) * A := by
            rw [← Matrix.mul_sub, ← Matrix.sub_mul]
    _ = B.transpose * (B - A) +
          (B - A).transpose * A := by
            rw [Matrix.transpose_sub]

/-- A fixed-basepoint estimate for a matrix field implies the
same kind of estimate for its Gram field `x ↦ (J x)ᵀ * J x`. -/
theorem localDifferenceEstimateAt_gram
    {J : X → Matrix (Fin m) (Fin n) ℝ} {xStar : X}
    (hJ : open scoped Matrix.Norms.Elementwise in LocalDifferenceEstimateAt J xStar) :
    (open scoped Matrix.Norms.Elementwise in
      LocalDifferenceEstimateAt (fun x ↦ (J x).transpose * J x) xStar) := by
  rcases exists_localL2OpNorm_difference_le hJ with ⟨δ, c, hJdiff⟩
  let C : ℝ := (2 * matrixL2OperatorNorm (J xStar) + c.1) * c.1
  have hC_pos : 0 < C := by
    -- The Gram coefficient is positive because the local Jacobian bound has positive slope.
    dsimp [C]
    have hFront : 0 < 2 * matrixL2OperatorNorm (J xStar) + c.1 := by
      have hNorm : 0 ≤ matrixL2OperatorNorm (J xStar) :=
        (open scoped Matrix.Norms.L2Operator in norm_nonneg (J xStar))
      linarith [c.2, hNorm]
    exact mul_pos hFront c.2
  refine ⟨⟨min δ.1 1, lt_min δ.2 zero_lt_one⟩, ⟨C, hC_pos⟩, ?_⟩
  intro x hx
  have hxδ : x ∈ Metric.ball xStar δ.1 := by
    -- Shrinking to `min δ 1` keeps the original local perturbation witness available.
    have hx' : dist x xStar < min δ.1 1 := by
      simpa [Metric.mem_ball] using hx
    simpa [Metric.mem_ball] using lt_of_lt_of_le hx' (min_le_left _ _)
  have hxOne : ‖x - xStar‖ ≤ 1 := by
    -- The extra `1` in the radius makes the perturbation itself uniformly bounded by `c`.
    have hx' : ‖x - xStar‖ < min δ.1 1 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hx
    exact (le_of_lt hx').trans (min_le_right _ _)
  have hDelta :
      matrixL2OperatorNorm (J x - J xStar) ≤ c.1 * ‖x - xStar‖ := hJdiff x hxδ
  have hDeltaBound : matrixL2OperatorNorm (J x - J xStar) ≤ c.1 := by
    -- On the unit-shrunk ball, the perturbation estimate yields an absolute `ℓ₂` bound.
    calc
      matrixL2OperatorNorm (J x - J xStar) ≤ c.1 * ‖x - xStar‖ := hDelta
      _ ≤ c.1 * 1 := by
            exact mul_le_mul_of_nonneg_left hxOne (le_of_lt c.2)
      _ = c.1 := by ring
  have hJStarNonneg : 0 ≤ matrixL2OperatorNorm (J xStar) :=
    (open scoped Matrix.Norms.L2Operator in norm_nonneg (J xStar))
  have hDeltaNonneg : 0 ≤ matrixL2OperatorNorm (J x - J xStar) :=
    (open scoped Matrix.Norms.L2Operator in norm_nonneg (J x - J xStar))
  have hJStarPlusCNonneg : 0 ≤ matrixL2OperatorNorm (J xStar) + c.1 := by
    linarith [hJStarNonneg, c.2]
  have hJxBound : matrixL2OperatorNorm (J x) ≤ matrixL2OperatorNorm (J xStar) + c.1 := by
    -- Rewrite `J x` as perturbation plus base value and apply the triangle inequality once.
    have hDecomp : (J x - J xStar) + J xStar = J x := by
      exact sub_add_cancel (J x) (J xStar)
    calc
      matrixL2OperatorNorm (J x) = matrixL2OperatorNorm ((J x - J xStar) + J xStar) := by rw [hDecomp]
      _ ≤ matrixL2OperatorNorm (J x - J xStar) + matrixL2OperatorNorm (J xStar) :=
            (open scoped Matrix.Norms.L2Operator in norm_add_le (J x - J xStar) (J xStar))
      _ ≤ c.1 + matrixL2OperatorNorm (J xStar) := by
            exact add_le_add hDeltaBound le_rfl
      _ = matrixL2OperatorNorm (J xStar) + c.1 := by ring
  have hTransposeJx : matrixL2OperatorNorm ((J x).transpose) = matrixL2OperatorNorm (J x) := by
    -- The spectral norm is invariant under transpose over `ℝ`.
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.l2_opNorm_conjTranspose (J x)
  have hTransposeDelta :
      matrixL2OperatorNorm ((J x - J xStar).transpose) = matrixL2OperatorNorm (J x - J xStar) := by
    -- The same transpose invariance applies to the perturbation matrix.
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.l2_opNorm_conjTranspose (J x - J xStar)
  have hTerm1 :
      matrixL2OperatorNorm ((J x).transpose * (J x - J xStar)) ≤
        (matrixL2OperatorNorm (J xStar) + c.1) * (c.1 * ‖x - xStar‖) := by
    -- Bound the first Gram term by the local Jacobian bound times the perturbation size.
    calc
      matrixL2OperatorNorm ((J x).transpose * (J x - J xStar))
          ≤ matrixL2OperatorNorm ((J x).transpose) * matrixL2OperatorNorm (J x - J xStar) := by
            simpa using Matrix.l2_opNorm_mul (J x).transpose (J x - J xStar)
      _ = matrixL2OperatorNorm (J x) * matrixL2OperatorNorm (J x - J xStar) := by rw [hTransposeJx]
      _ ≤ (matrixL2OperatorNorm (J xStar) + c.1) * matrixL2OperatorNorm (J x - J xStar) := by
            exact mul_le_mul_of_nonneg_right hJxBound hDeltaNonneg
      _ ≤ (matrixL2OperatorNorm (J xStar) + c.1) * (c.1 * ‖x - xStar‖) := by
            exact mul_le_mul_of_nonneg_left hDelta hJStarPlusCNonneg
  have hTerm2 :
      matrixL2OperatorNorm ((J x - J xStar).transpose * J xStar) ≤
        matrixL2OperatorNorm (J xStar) * (c.1 * ‖x - xStar‖) := by
    -- Bound the second Gram term with the fixed base Jacobian norm.
    calc
      matrixL2OperatorNorm ((J x - J xStar).transpose * J xStar)
          ≤ matrixL2OperatorNorm ((J x - J xStar).transpose) * matrixL2OperatorNorm (J xStar) := by
            simpa using Matrix.l2_opNorm_mul (J x - J xStar).transpose (J xStar)
      _ = matrixL2OperatorNorm (J x - J xStar) * matrixL2OperatorNorm (J xStar) := by rw [hTransposeDelta]
      _ ≤ (c.1 * ‖x - xStar‖) * matrixL2OperatorNorm (J xStar) := by
            exact mul_le_mul_of_nonneg_right hDelta hJStarNonneg
      _ = matrixL2OperatorNorm (J xStar) * (c.1 * ‖x - xStar‖) := by ring
  calc
    matrixMaxEntryNorm ((J x).transpose * J x - (J xStar).transpose * J xStar)
        ≤ matrixL2OperatorNorm ((J x).transpose * J x - (J xStar).transpose * J xStar) := by
          exact
            matrixMaxEntryNorm_le_matrixL2OperatorNorm
              ((J x).transpose * J x - (J xStar).transpose * J xStar)
    _ = matrixL2OperatorNorm ((J x).transpose * (J x - J xStar) +
          (J x - J xStar).transpose * J xStar) := by
          rw [gram_sub_gram_eq]
    _ ≤ matrixL2OperatorNorm ((J x).transpose * (J x - J xStar)) +
          matrixL2OperatorNorm ((J x - J xStar).transpose * J xStar) := by
          exact (open scoped Matrix.Norms.L2Operator in
            norm_add_le ((J x).transpose * (J x - J xStar))
              ((J x - J xStar).transpose * J xStar))
    _ ≤ (matrixL2OperatorNorm (J xStar) + c.1) * (c.1 * ‖x - xStar‖) +
          matrixL2OperatorNorm (J xStar) * (c.1 * ‖x - xStar‖) := by
          exact add_le_add hTerm1 hTerm2
    _ = C * ‖x - xStar‖ := by
          dsimp [C]
          ring

/-- A local max-entry estimate and positive definiteness on a ball yield nearby
invertibility and a uniform spectral bound for the inverses. -/
theorem exists_local_isUnit_and_inv_l2OpNorm_le
    {A : X → Matrix (Fin n) (Fin n) ℝ} {xStar : X}
    (hA : open scoped Matrix.Norms.Elementwise in LocalDifferenceEstimateAt A xStar)
    (hPosDef :
      ∃ δ : {δ : ℝ // 0 < δ},
        ∀ x : X,
          x ∈ Metric.ball xStar δ.1 →
            (A x).PosDef) :
    ∃ δ : {δ : ℝ // 0 < δ}, ∃ M : {M : ℝ // 0 < M},
      ∀ x : X,
        x ∈ Metric.ball xStar δ.1 →
          IsUnit (A x) ∧ matrixL2OperatorNorm ((A x)⁻¹) ≤ M.1 := by
  classical
  rcases exists_localL2OpNorm_difference_le hA with ⟨δA, c, hADiff⟩
  rcases hPosDef with ⟨δPos, hPosDef⟩
  have hxStarPos : xStar ∈ Metric.ball xStar δPos.1 := by
    simpa [Metric.mem_ball] using δPos.2
  have hRootPosDef : (A xStar).PosDef := hPosDef xStar hxStarPos
  have hRootUnit : IsUnit (A xStar) := hRootPosDef.isUnit
  cases n with
  | zero =>
    have hnonneg : 0 ≤ matrixL2OperatorNorm ((A xStar)⁻¹) :=
      (open scoped Matrix.Norms.L2Operator in norm_nonneg ((A xStar)⁻¹))
    refine ⟨⟨1, zero_lt_one⟩,
      ⟨matrixL2OperatorNorm ((A xStar)⁻¹) + 1, add_pos_of_nonneg_of_pos hnonneg zero_lt_one⟩, ?_⟩
    intro x _
    -- All matrices of size zero are equal, even at distinct points of the domain.
    have hEq : A x = A xStar := Subsingleton.elim _ _
    rw [hEq]
    exact ⟨hRootUnit, le_add_of_nonneg_right zero_le_one⟩
  | succ n =>
    let α : ℝ := matrixL2OperatorNorm ((A xStar)⁻¹)
    let β : ℝ := 1 / (α + 1)
    let ε : ℝ := min δA.1 (min δPos.1 (β / max c.1 1))
    have hα_nonneg : 0 ≤ α := by
      dsimp [α]
      exact (open scoped Matrix.Norms.L2Operator in norm_nonneg ((A xStar)⁻¹))
    have hβ_pos : 0 < β := by
      dsimp [β]
      have hα1_pos : 0 < α + 1 := by linarith
      exact one_div_pos.mpr hα1_pos
    have hε_pos : 0 < ε := by
      have hmax_pos : 0 < max c.1 1 := by
        exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      dsimp [ε]
      refine lt_min δA.2 ?_
      refine lt_min δPos.2 ?_
      exact div_pos hβ_pos hmax_pos
    have hNormL2 :
        IsMatrixNorm (matrixL2OperatorNorm : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ → ℝ) :=
      ⟨fun B ↦ (open scoped Matrix.Norms.L2Operator in norm_nonneg B),
       fun B ↦ (open scoped Matrix.Norms.L2Operator in norm_eq_zero (a := B)),
       fun a B ↦ by
         simpa only [Real.norm_eq_abs] using (open scoped Matrix.Norms.L2Operator in norm_smul a B),
       fun B D ↦ (open scoped Matrix.Norms.L2Operator in norm_add_le B D)⟩
    have hSubL2 :
        MatrixNormSubmultiplicative
          (matrixL2OperatorNorm : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ → ℝ) :=
      ⟨Matrix.l2_opNorm_mul⟩
    have hOneL2 : matrixL2OperatorNorm (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = 1 := by
      unfold matrixL2OperatorNorm
      rw [Matrix.cstar_norm_def, map_one]
      exact ContinuousLinearMap.norm_id (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin (n + 1)))
    have hαβ : α * β < 1 := by
      -- The standard perturbation threshold `β = 1 / (α + 1)` is strictly admissible.
      have hα1_pos : 0 < α + 1 := by linarith
      dsimp [β]
      rw [mul_one_div]
      exact (div_lt_iff₀ hα1_pos).2 (by linarith)
    have hM_pos : 0 < α / (1 - α * β) + 1 := by
      -- Add `1` to the Neumann bound so the existential constant is manifestly positive.
      have hden_pos : 0 < 1 - α * β := sub_pos.mpr hαβ
      have hfrac_nonneg : 0 ≤ α / (1 - α * β) := by
        exact div_nonneg hα_nonneg hden_pos.le
      linarith
    refine ⟨⟨ε, hε_pos⟩, ⟨α / (1 - α * β) + 1, hM_pos⟩, ?_⟩
    intro x hx
    have hε_le_A : ε ≤ δA.1 := by
      dsimp [ε]
      exact min_le_left _ _
    have hε_le_small : ε ≤ β / max c.1 1 := by
      dsimp [ε]
      exact le_trans (min_le_right _ _) (min_le_right _ _)
    have hxε : dist x xStar < ε := by
      simpa [Metric.mem_ball] using hx
    have hxA : x ∈ Metric.ball xStar δA.1 := by
      simpa [Metric.mem_ball] using lt_of_lt_of_le hxε hε_le_A
    have hxnorm : ‖x - xStar‖ < ε := by
      simpa [Metric.mem_ball, dist_eq_norm] using hx
    have hxnorm_le : ‖x - xStar‖ ≤ ε := le_of_lt hxnorm
    have hmax_pos : 0 < max c.1 1 := zero_lt_one.trans_le (le_max_right _ _)
    have hpert : matrixL2OperatorNorm (A xStar - A x) ≤ β := by
      calc
        matrixL2OperatorNorm (A xStar - A x) = matrixL2OperatorNorm (A x - A xStar) := by
          exact (open scoped Matrix.Norms.L2Operator in norm_sub_rev _ _)
        _ ≤ c.1 * ‖x - xStar‖ := hADiff x hxA
        _ ≤ c.1 * ε := by
              exact mul_le_mul_of_nonneg_left hxnorm_le (le_of_lt c.2)
        _ ≤ c.1 * (β / max c.1 1) := by
              exact mul_le_mul_of_nonneg_left hε_le_small (le_of_lt c.2)
        _ ≤ max c.1 1 * (β / max c.1 1) := by
              exact mul_le_mul_of_nonneg_right (le_max_left _ _) (div_nonneg hβ_pos.le hmax_pos.le)
        _ = β := by
              field_simp [hmax_pos.ne']
    have hNeumann :=
      Matrix.isUnit_and_matrixNorm_inv_le_of_sub_le
        (N := matrixL2OperatorNorm) hNormL2 hSubL2 hOneL2
        (A := A xStar) (B := A x) (α := α) (β := β)
        hRootUnit le_rfl hpert hαβ
    exact ⟨hNeumann.1, hNeumann.2.trans (le_add_of_nonneg_right zero_le_one)⟩

/-- The nonsingular inverse of a locally controlled matrix field that is positive definite
on a ball satisfies a local first-order max-entry estimate at the center. -/
theorem localDifferenceEstimateAt_inv
    {A : X → Matrix (Fin n) (Fin n) ℝ} {xStar : X}
    (hA : open scoped Matrix.Norms.Elementwise in LocalDifferenceEstimateAt A xStar)
    (hPosDef :
      ∃ δ : {δ : ℝ // 0 < δ},
        ∀ x : X,
          x ∈ Metric.ball xStar δ.1 →
            (A x).PosDef) :
    (open scoped Matrix.Norms.Elementwise in LocalDifferenceEstimateAt (fun x : X ↦ (A x)⁻¹) xStar) := by
  rcases exists_localL2OpNorm_difference_le hA with ⟨δA, c, hADiff⟩
  rcases exists_local_isUnit_and_inv_l2OpNorm_le hA hPosDef with ⟨δInv, M, hInvCtl⟩
  let ε : ℝ := min δA.1 δInv.1
  let C : ℝ := M.1 * M.1 * c.1
  have hC_pos : 0 < C := by
    dsimp [C]
    exact mul_pos (mul_pos M.2 M.2) c.2
  refine ⟨⟨ε, by
    dsimp [ε]
    exact lt_min δA.2 δInv.2⟩, ⟨C, hC_pos⟩, ?_⟩
  intro x hx
  have hε_le_A : ε ≤ δA.1 := by
    dsimp [ε]
    exact min_le_left _ _
  have hε_le_inv : ε ≤ δInv.1 := by
    dsimp [ε]
    exact min_le_right _ _
  have hxε : dist x xStar < ε := by
    simpa [Metric.mem_ball] using hx
  have hxA : x ∈ Metric.ball xStar δA.1 := by
    simpa [Metric.mem_ball] using lt_of_lt_of_le hxε hε_le_A
  have hxInv : x ∈ Metric.ball xStar δInv.1 := by
    simpa [Metric.mem_ball] using lt_of_lt_of_le hxε hε_le_inv
  have hxStarInv : xStar ∈ Metric.ball xStar δInv.1 := by
    simpa [Metric.mem_ball] using δInv.2
  rcases hInvCtl x hxInv with ⟨hUnitx, hInvNormx⟩
  rcases hInvCtl xStar hxStarInv with ⟨hUnitStar, hInvNormStar⟩
  have hUnitIff : IsUnit (A x) ↔ IsUnit (A xStar) := by
    exact ⟨fun _ ↦ hUnitStar, fun _ ↦ hUnitx⟩
  have hDiffRev : matrixL2OperatorNorm (A xStar - A x) ≤ c.1 * ‖x - xStar‖ := by
    -- Fix the subtraction orientation once so `Matrix.inv_sub_inv` matches the middle factor.
    calc
      matrixL2OperatorNorm (A xStar - A x) = matrixL2OperatorNorm (A x - A xStar) := by
        exact (open scoped Matrix.Norms.L2Operator in norm_sub_rev _ _)
      _ ≤ c.1 * ‖x - xStar‖ := hADiff x hxA
  have hFirstMul :
      matrixL2OperatorNorm ((A x)⁻¹) * matrixL2OperatorNorm (A xStar - A x) ≤ M.1 * (c.1 * ‖x - xStar‖) := by
    have hStep1 :
        matrixL2OperatorNorm ((A x)⁻¹) * matrixL2OperatorNorm (A xStar - A x) ≤
          M.1 * matrixL2OperatorNorm (A xStar - A x) := by
      exact mul_le_mul_of_nonneg_right hInvNormx (open scoped Matrix.Norms.L2Operator in norm_nonneg _)
    have hStep2 :
        M.1 * matrixL2OperatorNorm (A xStar - A x) ≤ M.1 * (c.1 * ‖x - xStar‖) := by
      exact mul_le_mul_of_nonneg_left hDiffRev (le_of_lt M.2)
    exact hStep1.trans hStep2
  have hMulNorm :
      matrixL2OperatorNorm ((A x)⁻¹ * (A xStar - A x)) ≤
        matrixL2OperatorNorm ((A x)⁻¹) * matrixL2OperatorNorm (A xStar - A x) := by
    simpa using Matrix.l2_opNorm_mul (A x)⁻¹ (A xStar - A x)
  have hScaledNonneg : 0 ≤ M.1 * (c.1 * ‖x - xStar‖) := by
    have hInnerNonneg : 0 ≤ c.1 * ‖x - xStar‖ := by
      exact mul_nonneg (le_of_lt c.2) (norm_nonneg _)
    exact mul_nonneg (le_of_lt M.2) hInnerNonneg
  calc
    matrixMaxEntryNorm ((A x)⁻¹ - (A xStar)⁻¹)
        ≤ matrixL2OperatorNorm ((A x)⁻¹ - (A xStar)⁻¹) := by
          exact
            matrixMaxEntryNorm_le_matrixL2OperatorNorm ((A x)⁻¹ - (A xStar)⁻¹)
    _ = matrixL2OperatorNorm ((A x)⁻¹ * (A xStar - A x) * (A xStar)⁻¹) := by
          rw [Matrix.inv_sub_inv hUnitIff]
    _ ≤ matrixL2OperatorNorm ((A x)⁻¹ * (A xStar - A x)) * matrixL2OperatorNorm ((A xStar)⁻¹) := by
          simpa using Matrix.l2_opNorm_mul ((A x)⁻¹ * (A xStar - A x)) ((A xStar)⁻¹)
    _ ≤ (matrixL2OperatorNorm ((A x)⁻¹) * matrixL2OperatorNorm (A xStar - A x)) *
          matrixL2OperatorNorm ((A xStar)⁻¹) := by
          exact mul_le_mul_of_nonneg_right hMulNorm (open scoped Matrix.Norms.L2Operator in norm_nonneg _)
    _ ≤ (M.1 * (c.1 * ‖x - xStar‖)) * matrixL2OperatorNorm ((A xStar)⁻¹) := by
          exact mul_le_mul_of_nonneg_right hFirstMul (open scoped Matrix.Norms.L2Operator in norm_nonneg _)
    _ ≤ (M.1 * (c.1 * ‖x - xStar‖)) * M.1 := by
          exact mul_le_mul_of_nonneg_left hInvNormStar hScaledNonneg
    _ = C * ‖x - xStar‖ := by
          dsimp [C]
          ring

end Matrix
