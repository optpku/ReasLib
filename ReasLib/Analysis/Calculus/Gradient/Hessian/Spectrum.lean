/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import ReasLib.Analysis.Calculus.Gradient.Hessian.Curvature
public import ReasLib.Analysis.Calculus.Gradient.Hessian.Matrix
import Mathlib.Tactic.Linarith

/-!
# The least Hessian eigenvalue and the Rayleigh quotient

The Rayleigh quotient of the Hessian is its quadratic value divided by the
squared norm of the direction. At a twice continuously differentiable point in a
nontrivial finite-dimensional real inner-product space, the Hessian has a least
eigenvalue. This eigenvalue bounds the Rayleigh quotient below in every nonzero direction.
In standard Euclidean coordinates, the operator and its matrix have the same
infimum of the real spectrum.
-/

@[expose] public section

noncomputable section

/-- The Hessian Rayleigh quotient in direction `y` is the Hessian quadratic value
divided by the squared norm of `y`. -/
theorem rayleighQuotient_hessianAt_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {z y : E} :
    ContinuousLinearMap.rayleighQuotient (hessianAt f z) y =
      hessianQuadraticAt f z y / ‖y‖ ^ 2 := by
  rw [ContinuousLinearMap.rayleighQuotient, hessianQuadraticAt_eq_reApplyInnerSelf,
    hessianAt_eq_hessian]

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The infimum of the real spectrum of the intrinsic Hessian of `f` at `x`. If the Hessian
is self-adjoint and the space has positive dimension, this is its least eigenvalue.
In particular, twice continuous differentiability at `x` makes the Hessian self-adjoint. -/
abbrev hessianLeastEigenvalue (f : E → ℝ) (x : E) : ℝ :=
  sInf (spectrum ℝ (hessian f x))

/-- On real Euclidean space, the infimum of the real spectrum of the intrinsic Hessian agrees
with the infimum of the real spectrum of its standard-basis matrix. -/
theorem hessianLeastEigenvalue_eq_sInf_spectrum_hessianMatrix {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    hessianLeastEigenvalue f x = sInf (spectrum ℝ (ConvexAnalysis.hessian f x)) := by
  have hs := AlgEquiv.spectrum_eq (R := ℝ)
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).toAlgEquiv (ConvexAnalysis.hessian f x)
  rw [StarAlgEquiv.coe_toAlgEquiv, ConvexAnalysis.toEuclideanCLM_hessian, ← hessian_def] at hs
  exact congrArg sInf hs

/-- At a twice continuously differentiable point, a least Hessian eigenvalue `λ` bounds
the Hessian quadratic value in every nonzero direction `y` from below by `λ * ‖y‖²`. -/
theorem leastEigenvalue_mul_normSq_le_hessianQuadraticAt
    {f : E → ℝ} {z y : E} {lambda : ℝ}
    (hy : y ≠ 0)
    (hC2z : ContDiffAt ℝ 2 f z)
    (hLeast :
      IsLeast {μ : ℝ | Module.End.HasEigenvalue (hessianAt f z).toLinearMap μ} lambda) :
    lambda * ‖y‖ ^ (2 : ℕ) ≤ hessianQuadraticAt f z y := by
  have hNontrivial : Nontrivial E := ⟨⟨y, 0, hy⟩⟩
  have hSymm :
      ((hessianAt f z).toLinearMap).IsSymmetric := by
    rw [hessianAt_eq_hessian]
    exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hessian_isSelfAdjoint hC2z)
  have hBddBelow :
      BddBelow
        (Set.range
          (fun x : {x : E // x ≠ 0} ↦
            ContinuousLinearMap.rayleighQuotient (hessianAt f z) x)) := by
    refine ⟨-‖hessianAt f z‖, ?_⟩
    intro r hr
    rcases hr with ⟨v, rfl⟩
    -- The Rayleigh quotient is uniformly bounded below by `-‖hessianAt f z‖`.
    have hv := (hessianAt f z).rayleighQuotient_le_norm v
    have habs := abs_le.mp hv
    linarith
  have hInfEigen :
      Module.End.HasEigenvalue
        (hessianAt f z).toLinearMap
        (⨅ x : {x : E // x ≠ 0},
          ContinuousLinearMap.rayleighQuotient (hessianAt f z) x) := by
    -- Symmetry identifies the Rayleigh infimum as an eigenvalue.
    simpa [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply] using
      (@LinearMap.IsSymmetric.hasEigenvalue_iInf_of_finiteDimensional
        ℝ _ E _ _ _ (hessianAt f z).toLinearMap hNontrivial hSymm)
  have hRay :
      lambda ≤ ContinuousLinearMap.rayleighQuotient (hessianAt f z) y := by
    calc
      lambda ≤
          ⨅ x : {x : E // x ≠ 0},
            ContinuousLinearMap.rayleighQuotient (hessianAt f z) x := hLeast.2 hInfEigen
      _ ≤ ContinuousLinearMap.rayleighQuotient (hessianAt f z) y := ciInf_le hBddBelow ⟨y, hy⟩
  have hy_sq_pos : 0 < ‖y‖ ^ (2 : ℕ) := by
    exact pow_pos (norm_pos_iff.mpr hy) 2
  have hScaled :
      lambda ≤ hessianQuadraticAt f z y / ‖y‖ ^ (2 : ℕ) := by
    simpa [rayleighQuotient_hessianAt_eq] using hRay
  -- Multiply the Rayleigh lower bound back by `‖y‖²`.
  exact (le_div_iff₀ hy_sq_pos).mp hScaled

/-- At a twice continuously differentiable point, the Hessian operator on a nontrivial
finite-dimensional real inner-product space has a least real eigenvalue. -/
theorem exists_isLeast_hessianAt_eigenvalue
    [Nontrivial E] {f : E → ℝ} {z : E}
    (hC2z : ContDiffAt ℝ 2 f z) :
    ∃ lambda : ℝ,
      IsLeast {μ : ℝ | Module.End.HasEigenvalue (hessianAt f z).toLinearMap μ} lambda := by
  let lambda : ℝ :=
    ⨅ x : {x : E // x ≠ 0},
      ContinuousLinearMap.rayleighQuotient (hessianAt f z) x
  have hSymm :
      ((hessianAt f z).toLinearMap).IsSymmetric := by
    rw [hessianAt_eq_hessian]
    exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hessian_isSelfAdjoint hC2z)
  have hBddBelow :
      BddBelow
        (Set.range
          (fun x : {x : E // x ≠ 0} ↦
            ContinuousLinearMap.rayleighQuotient (hessianAt f z) x)) := by
    refine ⟨-‖hessianAt f z‖, ?_⟩
    intro r hr
    rcases hr with ⟨v, rfl⟩
    -- The operator norm bounds every Rayleigh quotient from below.
    have hv := (hessianAt f z).rayleighQuotient_le_norm v
    have habs := abs_le.mp hv
    linarith
  refine ⟨lambda, ?_⟩
  constructor
  · -- The Rayleigh infimum is itself an eigenvalue of the symmetric Hessian operator.
    simpa [lambda, ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply]
      using
        (LinearMap.IsSymmetric.hasEigenvalue_iInf_of_finiteDimensional
          (T := (hessianAt f z).toLinearMap) hSymm)
  · intro μ hμ
    rcases hμ.exists_hasEigenvector with ⟨u, hu⟩
    have hu_sq_ne : ‖u‖ ^ (2 : ℕ) ≠ 0 :=
      pow_ne_zero 2 (norm_ne_zero_iff.mpr hu.2)
    have hRayleighEq :
        ContinuousLinearMap.rayleighQuotient (hessianAt f z) u = μ := by
      -- Evaluate the Rayleigh quotient on the eigenvector itself.
      calc
        ContinuousLinearMap.rayleighQuotient (hessianAt f z) u =
            hessianQuadraticAt f z u / ‖u‖ ^ (2 : ℕ) := by
              rw [rayleighQuotient_hessianAt_eq]
        _ = (μ * ‖u‖ ^ (2 : ℕ)) / ‖u‖ ^ (2 : ℕ) := by
              rw [hessianQuadraticAt_eq_mul_normSq_of_eigenvector hu.apply_eq_smul]
        _ = μ := by
              rw [div_eq_mul_inv, mul_assoc, mul_inv_cancel₀ hu_sq_ne, mul_one]
    calc
      lambda ≤ ContinuousLinearMap.rayleighQuotient (hessianAt f z) u := by
        exact ciInf_le hBddBelow ⟨u, hu.2⟩
      _ = μ := hRayleighEq
