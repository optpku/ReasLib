/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.LeastSquares.NormalEquation
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import ReasLib.Analysis.SpecialFunctions.ShiftedReciprocal
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The angle of a damped least-squares step

Fix a Jacobian `J` and a vector `g`. As positive damping `μ` increases, the
angle between the solution of `(Jᵀ J + μ I) s = -g` and `-g` is
nonincreasing. For nonzero `g`, diagonalizing `Jᵀ J` expresses the cosine
in terms of shifted reciprocals of the eigenvalues. When `g = 0`, the step
vanishes for every positive damping parameter.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 7.
-/

public section

open Matrix

namespace LevenbergMarquardt

variable {m n : ℕ}

/-- When the gradient vanishes, every positive-damping
Levenberg-Marquardt step is zero. -/
private lemma step_eq_zero_of_zero_gradient
    (J : Matrix (Fin m) (Fin n) ℝ) (step : EuclideanSpace ℝ (Fin n)) {μ : ℝ} (hμ : 0 < μ)
    (hstep : solvesLevenbergMarquardtNormalEquation J 0 μ step) :
    step = 0 := by
  -- The inverse formula collapses immediately when the right-hand side is the zero gradient.
  simpa using step_eq_neg_inv_mulVec_of_solves J 0 step hμ hstep

/-- For diagonal spectral data, the inverse of
`diag λ + μI` acts coordinatewise by division by `λ i + μ`. -/
private lemma diagonal_regularized_inverse_mulVec
    (diag : Fin n → ℝ) (v : EuclideanSpace ℝ (Fin n)) (μ : ℝ) (hμ : ∀ i, 0 < diag i + μ) :
    ((Matrix.diagonal diag + μ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹).mulVec v =
      fun i ↦ v i / (diag i + μ) := by
  have hdiag :
      Matrix.diagonal diag + μ • (1 : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun i ↦ diag i + μ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.diagonal, add_comm]
    · simp [Matrix.diagonal, hij]
  rw [hdiag, Matrix.inv_diagonal]
  ext i
  -- Once the matrix is diagonalized, the inverse and matrix-vector product are coordinatewise.
  simp [Matrix.mulVec_diagonal, div_eq_mul_inv]
  have hfun_unit : IsUnit (fun j : Fin n ↦ diag j + μ) := by
    refine Pi.isUnit_iff.mpr ?_
    intro j
    exact isUnit_iff_ne_zero.mpr (by linarith [hμ j])
  have hpoint :
      Ring.inverse (fun j : Fin n ↦ diag j + μ) i = (diag i + μ)⁻¹ := by
    simpa [Pi.inv_apply] using congrFun (Ring.inverse_unit hfun_unit.unit) i
  rw [hpoint]
  rw [mul_comm]

/-- In the nonzero-gradient regime, a positive-damping
Levenberg-Marquardt step cannot vanish. -/
private lemma lm_step_ne_zero_of_nonzero_gradient
    (J : Matrix (Fin m) (Fin n) ℝ) (g step : EuclideanSpace ℝ (Fin n)) {μ : ℝ} (_hμ : 0 < μ)
    (hstep : solvesLevenbergMarquardtNormalEquation J g μ step) (hg : g ≠ 0) :
    step ≠ 0 := by
  -- A zero step would force the regularized normal equation right-hand side `-g` to be zero.
  intro hzero
  have hsolve : (Jᵀ * J + μ • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec step = -g := by
    simpa [solvesLevenbergMarquardtNormalEquation] using hstep
  apply hg
  ext i
  have hneg : -(g.ofLp i) = 0 := by
    simpa [hzero] using congrFun hsolve.symm i
  exact neg_eq_zero.mp hneg

/-- Monotonicity of the cosine family on `Set.Ioi 0`
implies antitonicity of the corresponding angle family because `cos` is strictly decreasing on
`[0, π]`. -/
private lemma angle_antitoneOn_of_cosine_monotoneOn
    (g : EuclideanSpace ℝ (Fin n)) (s : ℝ → EuclideanSpace ℝ (Fin n))
    (hcos :
      MonotoneOn (fun μ : ℝ ↦ Real.cos (InnerProductGeometry.angle (s μ) (-g))) (Set.Ioi 0)) :
    AntitoneOn (fun μ : ℝ ↦ InnerProductGeometry.angle (s μ) (-g)) (Set.Ioi 0) := by
  intro μ hμ ν hν hμν
  -- The angle always lives in `[0, π]`, so the order can be recovered from the cosine order.
  have hμI :
      InnerProductGeometry.angle (s μ) (-g) ∈ Set.Icc (0 : ℝ) Real.pi := by
    exact ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
  have hνI :
      InnerProductGeometry.angle (s ν) (-g) ∈ Set.Icc (0 : ℝ) Real.pi := by
    exact ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
  have hcos_le :
      Real.cos (InnerProductGeometry.angle (s μ) (-g)) ≤
        Real.cos (InnerProductGeometry.angle (s ν) (-g)) :=
    hcos hμ hν hμν
  exact (Real.strictAntiOn_cos.le_iff_ge hμI hνI).1 hcos_le

/-- A Hermitian matrix acts diagonally in its orthonormal
eigenbasis after transporting the matrix action to Euclidean space. -/
private lemma hermitian_repr_toEuclideanLin_eq_eigenvalue_mul
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ((hA.eigenvectorBasis.repr (Matrix.toEuclideanLin A x)).ofLp i) =
      hA.eigenvalues i * ((hA.eigenvectorBasis.repr x).ofLp i) := by
  -- This is exactly mathlib's self-adjoint diagonalization formula, reindexed to the matrix API.
  simpa [Matrix.IsHermitian.eigenvectorBasis, Matrix.IsHermitian.eigenvalues,
    Matrix.IsHermitian.eigenvalues₀] using
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis_apply_self_apply
      finrank_euclideanSpace x ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm i)

/-- Adding the damping term `μI` shifts the spectral
coordinate action by `μ`. -/
private lemma hermitian_repr_regularized_toEuclideanLin_eq_shifted_eigenvalue_mul
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (x : EuclideanSpace ℝ (Fin n)) (μ : ℝ) (i : Fin n) :
    ((hA.eigenvectorBasis.repr (Matrix.toEuclideanLin (A + μ • (1 : Matrix (Fin n) (Fin n) ℝ)) x)).ofLp i) =
      (hA.eigenvalues i + μ) * ((hA.eigenvectorBasis.repr x).ofLp i) := by
  let b := hA.eigenvectorBasis
  show ((b.repr (Matrix.toEuclideanLin (A + μ • (1 : Matrix (Fin n) (Fin n) ℝ)) x)).ofLp i) =
    (hA.eigenvalues i + μ) * ((b.repr x).ofLp i)
  -- Split the regularized action into the Hermitian part and the scalar identity part.
  calc
    ((b.repr (Matrix.toEuclideanLin (A + μ • (1 : Matrix (Fin n) (Fin n) ℝ)) x)).ofLp i)
      = ((b.repr (Matrix.toEuclideanLin A x)).ofLp i) +
          ((b.repr (Matrix.toEuclideanLin (μ • (1 : Matrix (Fin n) (Fin n) ℝ)) x)).ofLp i) := by
          simp
    _ = hA.eigenvalues i * ((b.repr x).ofLp i) + μ * ((b.repr x).ofLp i) := by
          have hdiag :
              ((b.repr (Matrix.toEuclideanLin A x)).ofLp i) =
                hA.eigenvalues i * ((b.repr x).ofLp i) := by
            simpa [b] using hermitian_repr_toEuclideanLin_eq_eigenvalue_mul A hA x i
          rw [hdiag]
          simp
    _ = (hA.eigenvalues i + μ) * ((b.repr x).ofLp i) := by
          ring

/-- Projecting the regularized normal equation onto the
eigenbasis of `Jᵀ * J` yields the coordinate formula for the Levenberg-Marquardt step. -/
private lemma lm_step_coordinate_eq_neg_repr_div_shifted_eigenvalue
    (J : Matrix (Fin m) (Fin n) ℝ) (g step : EuclideanSpace ℝ (Fin n)) {μ : ℝ} (hμ : 0 < μ)
    (hstep : solvesLevenbergMarquardtNormalEquation J g μ step) (i : Fin n) :
    let A : Matrix (Fin n) (Fin n) ℝ := Jᵀ * J
    let hA : A.IsHermitian := by
      simpa [A] using Matrix.isHermitian_conjTranspose_mul_self J
    (((hA.eigenvectorBasis.repr step).ofLp i)) =
      -(((hA.eigenvectorBasis.repr g).ofLp i)) / (hA.eigenvalues i + μ) := by
  let A : Matrix (Fin n) (Fin n) ℝ := Jᵀ * J
  have hA : A.IsHermitian := by
    simpa [A] using Matrix.isHermitian_conjTranspose_mul_self J
  let b := hA.eigenvectorBasis
  show ((b.repr step).ofLp i) = -((b.repr g).ofLp i) / (hA.eigenvalues i + μ)
  have hsolve :
      Matrix.toEuclideanLin (A + μ • (1 : Matrix (Fin n) (Fin n) ℝ)) step = -g := by
    -- Rewrite the normal equation as an equality in Euclidean space before taking coordinates.
    ext k
    change (((A + μ • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec step.ofLp) k) = (-g.ofLp) k
    have hmul := (solvesLevenbergMarquardtNormalEquation_iff J g μ step).mp hstep
    exact congrFun hmul k
  have hcoord :
      (hA.eigenvalues i + μ) * ((b.repr step).ofLp i) = -((b.repr g).ofLp i) := by
    have hcoord_raw := congrArg (fun y : EuclideanSpace ℝ (Fin n) ↦ (b.repr y).ofLp i) hsolve
    change (b.repr (Matrix.toEuclideanLin (A + μ • 1) step)).ofLp i =
      (b.repr (-g)).ofLp i at hcoord_raw
    have hshift := hermitian_repr_regularized_toEuclideanLin_eq_shifted_eigenvalue_mul A hA step μ i
    rw [← hshift]
    simpa [b] using hcoord_raw
  have hdenom_pos : 0 < hA.eigenvalues i + μ := by
    have hnonneg : 0 ≤ hA.eigenvalues i := by
      simpa [A] using Matrix.eigenvalues_conjTranspose_mul_self_nonneg J i
    linarith
  have hdenom_ne : hA.eigenvalues i + μ ≠ 0 := ne_of_gt hdenom_pos
  -- Dividing the scalar coordinate equation by the positive shifted eigenvalue gives the formula.
  apply (eq_div_iff hdenom_ne).2
  simpa [mul_comm] using hcoord

/-- An orthonormal-basis coordinate formula for `step`
turns `⟪step,-g⟫` into a weighted sum of squared gradient coordinates. -/
private lemma parseval_inner_from_coordinate_formula
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (g step : EuclideanSpace ℝ (Fin n)) (eigs : Fin n → ℝ) {μ : ℝ}
    (hcoord : ∀ i, ((b.repr step).ofLp i) = -(((b.repr g).ofLp i) / (eigs i + μ))) :
    inner ℝ step (-g) = ∑ i, (((b.repr g).ofLp i) ^ 2) / (eigs i + μ) := by
  -- Parseval rewrites the numerator as a sum of eigenbasis coordinates.
  calc
    inner ℝ step (-g) = ∑ i, inner ℝ step (b i) * inner ℝ (b i) (-g) := by
      simpa using (OrthonormalBasis.sum_inner_mul_inner b step (-g)).symm
    _ = ∑ i, ((b.repr step).ofLp i) * (-((b.repr g).ofLp i)) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      calc
        inner ℝ step (b i) * inner ℝ (b i) (-g)
            = inner ℝ step (b i) * (-(inner ℝ (b i) g)) := by
                rw [inner_neg_right]
        _ = inner ℝ step (b i) * (-((b.repr g).ofLp i)) := by
                rw [b.repr_apply_apply]
        _ = inner ℝ (b i) step * (-((b.repr g).ofLp i)) := by
                rw [real_inner_comm]
        _ = ((b.repr step).ofLp i) * (-((b.repr g).ofLp i)) := by
                rw [← b.repr_apply_apply]
    _ = ∑ i, (-(((b.repr g).ofLp i) / (eigs i + μ))) * (-((b.repr g).ofLp i)) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [hcoord i]
    _ = ∑ i, (((b.repr g).ofLp i) ^ 2) / (eigs i + μ) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      ring

/-- Parseval rewrites the squared step norm in the eigenbasis
of `Jᵀ * J`. -/
private lemma parseval_norm_sq_from_coordinate_formula
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (g step : EuclideanSpace ℝ (Fin n)) (eigs : Fin n → ℝ) {μ : ℝ}
    (hcoord : ∀ i, ((b.repr step).ofLp i) = -(((b.repr g).ofLp i) / (eigs i + μ))) :
    ‖step‖ ^ 2 = ∑ i, (((b.repr g).ofLp i) ^ 2) / (eigs i + μ) ^ 2 := by
  -- The squared norm is the Parseval sum of squared eigenbasis coordinates.
  calc
    ‖step‖ ^ 2 = ∑ i, (((b.repr step).ofLp i) ^ 2) := by
      simpa [b.repr_apply_apply] using (OrthonormalBasis.sum_sq_inner_right b step).symm
    _ = ∑ i, (((b.repr g).ofLp i) ^ 2) / (eigs i + μ) ^ 2 := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [hcoord i]
      by_cases hzero : eigs i + μ = 0
      · simp [hzero]
      · field_simp [hzero]

/-- After diagonalizing `Jᵀ * J`, the cosine of the angle
between the Levenberg-Marquardt step and `-g` is a quotient of shifted reciprocal sums. -/
private lemma lm_diagonalized_cosine_formula
    (J : Matrix (Fin m) (Fin n) ℝ) (g step : EuclideanSpace ℝ (Fin n)) {μ : ℝ} (hμ : 0 < μ)
    (hstep : solvesLevenbergMarquardtNormalEquation J g μ step) :
    let A : Matrix (Fin n) (Fin n) ℝ := Jᵀ * J
    let hA : A.IsHermitian := by
      simpa [A] using Matrix.isHermitian_conjTranspose_mul_self J
    let b := hA.eigenvectorBasis
    let v : Fin n → ℝ := (b.repr g).ofLp
    Real.cos (InnerProductGeometry.angle step (-g)) =
      (∑ i, (v i) ^ 2 / (hA.eigenvalues i + μ)) /
        (‖g‖ * Real.sqrt (∑ i, (v i) ^ 2 / (hA.eigenvalues i + μ) ^ 2)) := by
  let A : Matrix (Fin n) (Fin n) ℝ := Jᵀ * J
  have hA : A.IsHermitian := by
    simpa [A] using Matrix.isHermitian_conjTranspose_mul_self J
  let b := hA.eigenvectorBasis
  let v : Fin n → ℝ := (b.repr g).ofLp
  have hcoord :
      ∀ i, ((b.repr step).ofLp i) = -(((b.repr g).ofLp i) / (hA.eigenvalues i + μ)) := by
    intro i
    simpa [A, b, neg_div] using
      lm_step_coordinate_eq_neg_repr_div_shifted_eigenvalue J g step hμ hstep i
  have hinner_raw :=
    parseval_inner_from_coordinate_formula b g step hA.eigenvalues hcoord
  have hnorm_sq_raw :=
    parseval_norm_sq_from_coordinate_formula b g step hA.eigenvalues hcoord
  have hinner_eq : inner ℝ step (-g) = ∑ i, (v i) ^ 2 / (hA.eigenvalues i + μ) := by
    simpa [v] using hinner_raw
  have hnorm_sq_eq : ‖step‖ ^ 2 = ∑ i, (v i) ^ 2 / (hA.eigenvalues i + μ) ^ 2 := by
    simpa [v] using hnorm_sq_raw
  have hsum_nonneg : 0 ≤ ∑ i, (v i) ^ 2 / (hA.eigenvalues i + μ) ^ 2 := by
    simpa [hnorm_sq_eq] using (show 0 ≤ ‖step‖ ^ 2 by positivity)
  have hstep_norm :
      Real.sqrt (∑ i, (v i) ^ 2 / (hA.eigenvalues i + μ) ^ 2) = ‖step‖ := by
    -- The second Parseval identity identifies the step norm with the square root of the
    -- scalar quotient denominator.
    apply (Real.sqrt_eq_iff_mul_self_eq hsum_nonneg (norm_nonneg _)).2
    simpa [pow_two] using hnorm_sq_eq.symm
  show
    Real.cos (InnerProductGeometry.angle step (-g)) =
      (∑ i, (v i) ^ 2 / (hA.eigenvalues i + μ)) /
        (‖g‖ * Real.sqrt (∑ i, (v i) ^ 2 / (hA.eigenvalues i + μ) ^ 2))
  -- Substituting the Parseval formulas into `cos_angle` yields the spectral quotient directly.
  calc
    Real.cos (InnerProductGeometry.angle step (-g))
        = inner ℝ step (-g) / (‖step‖ * ‖-g‖) := by
            rw [InnerProductGeometry.cos_angle]
    _ = (∑ i, (v i) ^ 2 / (hA.eigenvalues i + μ)) / (‖step‖ * ‖g‖) := by
          rw [hinner_eq]
          simp
    _ = (∑ i, (v i) ^ 2 / (hA.eigenvalues i + μ)) /
          (‖g‖ * Real.sqrt (∑ i, (v i) ^ 2 / (hA.eigenvalues i + μ) ^ 2)) := by
          rw [mul_comm, ← hstep_norm]

/-- For a nonzero gradient, the angle between the damped step and the negative gradient
is antitone in the positive damping parameter. -/
private lemma lm_angle_antitone_of_nonzero_gradient
    (J : Matrix (Fin m) (Fin n) ℝ) (g : EuclideanSpace ℝ (Fin n)) (s : ℝ → EuclideanSpace ℝ (Fin n))
    (h_step : ∀ ⦃μ : ℝ⦄, 0 < μ → solvesLevenbergMarquardtNormalEquation J g μ (s μ))
    (hg : g ≠ 0) :
    AntitoneOn (fun μ : ℝ ↦ InnerProductGeometry.angle (s μ) (-g)) (Set.Ioi 0) := by
  refine angle_antitoneOn_of_cosine_monotoneOn g s ?_
  have hs_ne : ∀ ⦃μ : ℝ⦄, 0 < μ → s μ ≠ 0 := by
    intro μ hμ
    -- The spectral rewrite only makes sense on the nontrivial branch, so record that the LM
    -- step stays nonzero whenever the gradient is nonzero.
    exact lm_step_ne_zero_of_nonzero_gradient J g (s μ) hμ (h_step hμ) hg
  let A : Matrix (Fin n) (Fin n) ℝ := Jᵀ * J
  have hA : A.IsHermitian := by
    simpa [A] using Matrix.isHermitian_conjTranspose_mul_self J
  let b := hA.eigenvectorBasis
  let v : Fin n → ℝ := (b.repr g).ofLp
  have hcos_formula :
      ∀ ⦃μ : ℝ⦄, 0 < μ →
        Real.cos (InnerProductGeometry.angle (s μ) (-g)) =
          (∑ i, (v i) ^ 2 / (hA.eigenvalues i + μ)) /
            (‖g‖ * Real.sqrt (∑ i, (v i) ^ 2 / (hA.eigenvalues i + μ) ^ 2)) := by
    intro μ hμ
    simpa [A, b, v] using lm_diagonalized_cosine_formula J g (s μ) hμ (h_step hμ)
  have heigs_nonneg : ∀ i, 0 ≤ hA.eigenvalues i := by
    intro i
    simpa [A] using Matrix.eigenvalues_conjTranspose_mul_self_nonneg J i
  have hv : v ≠ 0 := by
    -- The spectral coordinates vanish exactly when `g` vanishes, which is excluded here.
    intro hv0
    apply hg
    apply b.repr.injective
    ext i
    simpa [v] using congrFun hv0 i
  have hquot_monotone :
      MonotoneOn
        (fun μ : ℝ ↦
          (∑ i, (v i) ^ 2 / (hA.eigenvalues i + μ)) /
            Real.sqrt (∑ i, (v i) ^ 2 / (hA.eigenvalues i + μ) ^ 2))
        (Set.Ioi 0) :=
    ShiftedReciprocal.monotoneOn_sum_div_sqrt_sum_sq heigs_nonneg v hv
  intro μ hμ ν hν hμν
  -- The shifted reciprocal quotient is monotone, and dividing by the fixed positive constant `‖g‖`
  -- preserves that order.
  change
    Real.cos (InnerProductGeometry.angle (s μ) (-g)) ≤
      Real.cos (InnerProductGeometry.angle (s ν) (-g))
  rw [hcos_formula hμ, hcos_formula hν]
  have hscaled :
      ((∑ i, (v i) ^ 2 / (hA.eigenvalues i + μ)) /
          Real.sqrt (∑ i, (v i) ^ 2 / (hA.eigenvalues i + μ) ^ 2)) /
        ‖g‖ ≤
        ((∑ i, (v i) ^ 2 / (hA.eigenvalues i + ν)) /
            Real.sqrt (∑ i, (v i) ^ 2 / (hA.eigenvalues i + ν) ^ 2)) /
          ‖g‖ := by
    exact div_le_div_of_nonneg_right (hquot_monotone hμ hν hμν) (norm_nonneg g)
  simpa [div_div, mul_comm, mul_left_comm, mul_assoc] using hscaled

/-- Fix a Jacobian matrix `J` and a vector `g`, and for each
damping parameter `μ > 0` let `s μ` solve the regularized normal equation
`(Jᵀ * J + μ • 1).mulVec (s μ) = -g`. Then the angle between `s μ` and `-g` is antitone on
`Set.Ioi 0`, so it does not increase as `μ` increases. -/
theorem angle_antitoneOn
    (J : Matrix (Fin m) (Fin n) ℝ) (g : EuclideanSpace ℝ (Fin n)) (s : ℝ → EuclideanSpace ℝ (Fin n))
    (h_step : ∀ ⦃μ : ℝ⦄, 0 < μ → solvesLevenbergMarquardtNormalEquation J g μ (s μ)) :
    AntitoneOn (fun μ : ℝ ↦ InnerProductGeometry.angle (s μ) (-g)) (Set.Ioi 0) := by
  by_cases hg : g = 0
  · intro μ hμ ν hν hμν
    -- In the zero-gradient branch, both steps vanish, so the angle is constantly `π / 2`.
    have hsμ : s μ = 0 := step_eq_zero_of_zero_gradient J (s μ) hμ <| by
      simpa [hg] using h_step hμ
    have hsν : s ν = 0 := step_eq_zero_of_zero_gradient J (s ν) hν <| by
      simpa [hg] using h_step hν
    simp [hg, hsμ, hsν]
  · exact lm_angle_antitone_of_nonzero_gradient J g s h_step hg

end LevenbergMarquardt
