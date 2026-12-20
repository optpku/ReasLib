/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.Norm
public import ReasLib.Analysis.Normed.VectorNorm
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import ReasLib.Analysis.Seminorm.Separated
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Induced matrix norms

Two vector norms on real coordinate spaces induce a matrix norm by taking
the supremum of the output-to-input norm ratio over nonzero inputs.
This supremum is the least nonnegative constant in the matrix-vector norm
bound. With the same vector norm on both sides, the induced norm is
submultiplicative and takes value one on the identity in positive dimension.
Pulling back the vector norm by an invertible change of basis corresponds
to evaluating the original induced norm on the conjugated matrix.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming* (2006), Chapter 1.
-/

@[expose] public section

open Matrix
open scoped BigOperators Matrix

/-- The subordinate matrix norm formula takes the supremum of the output-to-input ratio
over nonzero coordinate vectors for two supplied real functions. -/
noncomputable def inducedMatrixNorm {m n : ℕ}
    (domainNorm : (Fin n → ℝ) → ℝ) (codomainNorm : (Fin m → ℝ) → ℝ) :
    Matrix (Fin m) (Fin n) ℝ → ℝ :=
  fun A ↦ sSup {r | ∃ x : Fin n → ℝ, x ≠ 0 ∧
    r = codomainNorm (A *ᵥ x) / domainNorm x}

/-- The subordinate matrix norm attached to vector norms on
`ℝ^n` and `ℝ^m` is the supremum of the matrix-to-vector norm ratio over nonzero vectors. -/
theorem inducedMatrixNorm_eq_sSup_ratio {m n : ℕ}
    (domainNorm : (Fin n → ℝ) → ℝ) (codomainNorm : (Fin m → ℝ) → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    inducedMatrixNorm domainNorm codomainNorm A =
      sSup {r | ∃ x : Fin n → ℝ, x ≠ 0 ∧
        r = codomainNorm (A *ᵥ x) / domainNorm x} := by
  -- This is exactly the defining formula of `inducedMatrixNorm`.
  rfl

namespace Matrix

/-- Matrix-vector multiplication is uniformly bounded relative to any two vector norms
on finite real coordinate spaces. -/
theorem exists_mulVec_norm_bound {m n : ℕ}
    (domainNorm : (Fin n → ℝ) → ℝ) (codomainNorm : (Fin m → ℝ) → ℝ)
    [hDomain : IsVectorNorm domainNorm] [hCodomain : IsVectorNorm codomainNorm]
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin n → ℝ, codomainNorm (A *ᵥ x) ≤ C * domainNorm x := by
  have hSeparated : hDomain.toSeminorm.IsNorm :=
    ⟨fun hx ↦ (hDomain.toSeminorm_eq_zero_iff _).mp hx⟩
  obtain ⟨D, hD, hDomainBound⟩ :=
    @Seminorm.exists_norm_le_mul _ _ _ hDomain.toSeminorm _ hSeparated
  obtain ⟨E, hE, hCodomainBound⟩ := hCodomain.toSeminorm.exists_le_mul_norm
  let T := (Matrix.mulVecLin A).toContinuousLinearMap
  refine ⟨E * ‖T‖ * D, mul_nonneg (mul_nonneg hE.le (norm_nonneg T)) hD.le, fun x ↦ ?_⟩
  calc
    codomainNorm (A *ᵥ x) ≤ E * ‖T x‖ := hCodomainBound (A *ᵥ x)
    _ ≤ E * (‖T‖ * ‖x‖) :=
      mul_le_mul_of_nonneg_left (T.le_opNorm x) hE.le
    _ ≤ E * (‖T‖ * (D * domainNorm x)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hDomainBound x) (norm_nonneg T)) hE.le
    _ = E * ‖T‖ * D * domainNorm x := by ring

/-- Every nonzero matrix-vector norm ratio is bounded above
by the induced matrix norm defined as the supremum of those ratios. -/
theorem ratio_le_inducedMatrixNorm {m n : ℕ}
    (domainNorm : (Fin n → ℝ) → ℝ) (codomainNorm : (Fin m → ℝ) → ℝ)
    [IsVectorNorm domainNorm] [IsVectorNorm codomainNorm]
    (A : Matrix (Fin m) (Fin n) ℝ) {x : Fin n → ℝ} (hx : x ≠ 0) :
    codomainNorm (A *ᵥ x) / domainNorm x ≤ inducedMatrixNorm domainNorm codomainNorm A := by
  -- stay on the raw supremum formula and obtain boundedness from a single
  -- global matrix-vector estimate, rather than transporting through an operator norm.
  rw [inducedMatrixNorm_eq_sSup_ratio]
  let ratioSet : Set ℝ := {r | ∃ y : Fin n → ℝ, y ≠ 0 ∧
    r = codomainNorm (A *ᵥ y) / domainNorm y}
  have hBdd : BddAbove ratioSet := by
    rcases exists_mulVec_norm_bound domainNorm codomainNorm A with ⟨C, hCnonneg, hC⟩
    refine ⟨C, ?_⟩
    intro r hr
    rcases hr with ⟨y, hy, rfl⟩
    have hy_norm_ne : domainNorm y ≠ 0 := by
      intro hy_zero
      exact hy ((IsVectorNorm.eq_zero_iff (f := domainNorm) y).1 hy_zero)
    have hy_norm_pos : 0 < domainNorm y := by
      exact lt_of_le_of_ne
        (IsVectorNorm.nonneg (f := domainNorm) y) (by simpa using hy_norm_ne.symm)
    -- Convert the pointwise bound into a ratio bound by dividing by the positive denominator.
    exact (div_le_iff₀ hy_norm_pos).2 (hC y)
  -- The current ratio is one element of the defining set, so it is below the supremum.
  exact le_csSup hBdd ⟨x, hx, rfl⟩

/-- Any global pointwise matrix-vector bound controls the
induced matrix norm obtained from the raw supremum formula. -/
theorem inducedMatrixNorm_le_of_mulVec_bound {m n : ℕ}
    (domainNorm : (Fin n → ℝ) → ℝ) (codomainNorm : (Fin m → ℝ) → ℝ)
    [IsVectorNorm domainNorm] [IsVectorNorm codomainNorm]
    (A : Matrix (Fin m) (Fin n) ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hMulVec : ∀ x : Fin n → ℝ, codomainNorm (A *ᵥ x) ≤ C * domainNorm x) :
    inducedMatrixNorm domainNorm codomainNorm A ≤ C := by
  let ratioSet : Set ℝ := {r | ∃ x : Fin n → ℝ, x ≠ 0 ∧
    r = codomainNorm (A *ᵥ x) / domainNorm x}
  have hratio_le : ∀ r ∈ ratioSet, r ≤ C := by
    intro r hr
    rcases hr with ⟨x, hx, rfl⟩
    have hx_norm_ne : domainNorm x ≠ 0 := by
      intro hx_zero
      exact hx ((IsVectorNorm.eq_zero_iff (f := domainNorm) x).1 hx_zero)
    have hx_norm_pos : 0 < domainNorm x := by
      exact lt_of_le_of_ne
        (IsVectorNorm.nonneg (f := domainNorm) x) (by simpa using hx_norm_ne.symm)
    -- Divide the assumed pointwise estimate by the positive norm of `x`.
    exact (div_le_iff₀ hx_norm_pos).2 (hMulVec x)
  -- eliminate the raw supremum directly by showing that every ratio lies
  -- below the same constant `C`.
  rw [inducedMatrixNorm_eq_sSup_ratio]
  by_cases hratio_nonempty : ratioSet.Nonempty
  · simpa [ratioSet] using (csSup_le hratio_nonempty hratio_le : sSup ratioSet ≤ C)
  · have hratio_empty : ratioSet = ∅ := Set.not_nonempty_iff_eq_empty.mp hratio_nonempty
    simpa [ratioSet, hratio_empty, Real.sSup_empty] using hC

/-- The raw supremum defining the induced matrix norm is
nonnegative because every matrix-vector ratio in the defining set is nonnegative. -/
theorem inducedMatrixNorm_nonneg {m n : ℕ}
    (domainNorm : (Fin n → ℝ) → ℝ) (codomainNorm : (Fin m → ℝ) → ℝ)
    [IsVectorNorm domainNorm] [IsVectorNorm codomainNorm]
    (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ inducedMatrixNorm domainNorm codomainNorm A := by
  -- Read the subordinate norm as a supremum of nonnegative ratios.
  rw [inducedMatrixNorm_eq_sSup_ratio]
  refine Real.sSup_nonneg ?_
  intro r hr
  rcases hr with ⟨x, hx, rfl⟩
  have hx_norm_ne : domainNorm x ≠ 0 := by
    intro hx_zero
    exact hx ((IsVectorNorm.eq_zero_iff (f := domainNorm) x).1 hx_zero)
  have hx_norm_pos : 0 < domainNorm x := by
    exact lt_of_le_of_ne (IsVectorNorm.nonneg (f := domainNorm) x) (by simpa using hx_norm_ne.symm)
  exact div_nonneg (IsVectorNorm.nonneg (f := codomainNorm) _) hx_norm_pos.le

/-- The subordinate matrix norm bounds matrix-vector multiplication relative to the
given domain and codomain vector norms. -/
theorem inducedMatrixNorm_mulVec_le {m n : ℕ}
    (domainNorm : (Fin n → ℝ) → ℝ) (codomainNorm : (Fin m → ℝ) → ℝ)
    [IsVectorNorm domainNorm] [IsVectorNorm codomainNorm]
    (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    codomainNorm (A *ᵥ x) ≤ inducedMatrixNorm domainNorm codomainNorm A * domainNorm x := by
  by_cases hx : x = 0
  · -- The zero vector case is immediate from `A *ᵥ 0 = 0`.
    subst hx
    simp [Matrix.mulVec_zero, IsVectorNorm.map_zero (f := codomainNorm) inferInstance,
      IsVectorNorm.map_zero (f := domainNorm) inferInstance]
  · have hx_norm_ne : domainNorm x ≠ 0 := by
      intro hx_zero
      exact hx ((IsVectorNorm.eq_zero_iff (f := domainNorm) x).1 hx_zero)
    have hx_norm_pos : 0 < domainNorm x := by
      exact lt_of_le_of_ne (IsVectorNorm.nonneg (f := domainNorm) x)
        (by simpa using hx_norm_ne.symm)
    -- The nonzero case is exactly the ratio estimate multiplied back by `domainNorm x`.
    exact (div_le_iff₀ hx_norm_pos).mp
      (ratio_le_inducedMatrixNorm domainNorm codomainNorm A hx)

/-- The induced matrix norm yields a consistent pair of vector and matrix norms. -/
instance inducedMatrixNorm_consistent {m n : ℕ}
    (domainNorm : (Fin n → ℝ) → ℝ) (codomainNorm : (Fin m → ℝ) → ℝ)
    [IsVectorNorm domainNorm] [IsVectorNorm codomainNorm] :
    MatrixNormConsistent domainNorm codomainNorm
      (inducedMatrixNorm domainNorm codomainNorm) where
  mulVec_le := inducedMatrixNorm_mulVec_le domainNorm codomainNorm

/-- Every square induced matrix norm is
submultiplicative. -/
instance inducedMatrixNorm_isSubmultiplicative {n : ℕ}
    (vectorNorm : (Fin n → ℝ) → ℝ) [IsVectorNorm vectorNorm] :
    MatrixNormSubmultiplicative
      (inducedMatrixNorm vectorNorm vectorNorm) := by
  refine ⟨?_⟩
  intro A B
  -- Control `(A * B) *ᵥ x` by two successive consistency bounds.
  refine inducedMatrixNorm_le_of_mulVec_bound vectorNorm vectorNorm (A := A * B)
    (C := inducedMatrixNorm vectorNorm vectorNorm A * inducedMatrixNorm vectorNorm vectorNorm B)
    (mul_nonneg
      (inducedMatrixNorm_nonneg vectorNorm vectorNorm A)
      (inducedMatrixNorm_nonneg vectorNorm vectorNorm B)) ?_
  intro x
  calc
    vectorNorm ((A * B) *ᵥ x) = vectorNorm (A *ᵥ (B *ᵥ x)) := by rw [Matrix.mulVec_mulVec]
    _ ≤ inducedMatrixNorm vectorNorm vectorNorm A * vectorNorm (B *ᵥ x) :=
          inducedMatrixNorm_mulVec_le vectorNorm vectorNorm A _
    _ ≤ inducedMatrixNorm vectorNorm vectorNorm A *
          (inducedMatrixNorm vectorNorm vectorNorm B * vectorNorm x) := by
            exact mul_le_mul_of_nonneg_left
              (inducedMatrixNorm_mulVec_le vectorNorm vectorNorm B x)
              (inducedMatrixNorm_nonneg vectorNorm vectorNorm A)
    _ = (inducedMatrixNorm vectorNorm vectorNorm A *
          inducedMatrixNorm vectorNorm vectorNorm B) * vectorNorm x := by ring

/-- Pull back a real coordinate function along multiplication by the matrix `P`. -/
def changeOfBasisVectorNorm {n : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (vectorNorm : (Fin n → ℝ) → ℝ) :
    (Fin n → ℝ) → ℝ :=
  fun x ↦ vectorNorm (P *ᵥ x)

/-- `changeOfBasisVectorNorm` is given by the formula `x ↦ ‖P x‖`. -/
theorem changeOfBasisVectorNorm_apply {n : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (vectorNorm : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    changeOfBasisVectorNorm P vectorNorm x = vectorNorm (P *ᵥ x) := by
  -- This is exactly the definition of the changed vector norm.
  rfl

/-- Under a nonsingular change of basis, the induced matrix
norm
becomes the conjugated norm `‖P A P⁻¹‖`. -/
theorem inducedMatrixNorm_changeOfBasis_eq {n : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P)
    (vectorNorm : (Fin n → ℝ) → ℝ) [IsVectorNorm vectorNorm]
    (A : Matrix (Fin n) (Fin n) ℝ) :
    inducedMatrixNorm (changeOfBasisVectorNorm P vectorNorm)
        (changeOfBasisVectorNorm P vectorNorm) A =
      inducedMatrixNorm vectorNorm vectorNorm (P * A * P⁻¹) := by
  obtain ⟨U, rfl⟩ := hP
  -- Compare the two ratio sets by transporting witnesses through the invertible change of basis.
  rw [inducedMatrixNorm_eq_sSup_ratio, inducedMatrixNorm_eq_sSup_ratio]
  have hUinj : Function.Injective ((↑U : Matrix (Fin n) (Fin n) ℝ) *ᵥ ·) :=
    Matrix.mulVec_injective_of_isUnit (Units.isUnit U)
  have hUinvinj : Function.Injective ((↑↑U⁻¹ : Matrix (Fin n) (Fin n) ℝ) *ᵥ ·) :=
    Matrix.mulVec_injective_of_isUnit (Units.isUnit U⁻¹)
  have hset :
      {r | ∃ x : Fin n → ℝ, x ≠ 0 ∧
        r = changeOfBasisVectorNorm ↑U vectorNorm (A *ᵥ x) /
          changeOfBasisVectorNorm ↑U vectorNorm x} =
      {r | ∃ x : Fin n → ℝ, x ≠ 0 ∧
        r = vectorNorm (((↑U : Matrix (Fin n) (Fin n) ℝ) * A * ↑↑U⁻¹) *ᵥ x) /
          vectorNorm x} := by
    ext r
    constructor
    · intro hr
      rcases hr with ⟨x, hx, rfl⟩
      -- Push the witness forward by `U`.
      refine ⟨(↑U : Matrix (Fin n) (Fin n) ℝ) *ᵥ x, ?_, ?_⟩
      · exact fun hUx => hx (hUinj <| by simp [hUx])
      · simp [changeOfBasisVectorNorm_apply, Matrix.mulVec_mulVec, mul_assoc]
    · intro hr
      rcases hr with ⟨x, hx, rfl⟩
      -- Pull the witness back by `U⁻¹`.
      refine ⟨(↑↑U⁻¹ : Matrix (Fin n) (Fin n) ℝ) *ᵥ x, ?_, ?_⟩
      · exact fun hUinvx => hx (hUinvinj <| by simpa using hUinvx)
      · simp [changeOfBasisVectorNorm_apply, Matrix.mulVec_mulVec, mul_assoc]
  simp [hset]

end Matrix

/-- An induced matrix norm coming from vector norms is again a matrix norm. -/
instance inducedMatrixNorm_isMatrixNorm {m n : ℕ}
    (domainNorm : (Fin n → ℝ) → ℝ) (codomainNorm : (Fin m → ℝ) → ℝ)
    [IsVectorNorm domainNorm] [IsVectorNorm codomainNorm] :
    IsMatrixNorm (inducedMatrixNorm domainNorm codomainNorm) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A
    exact inducedMatrixNorm_nonneg domainNorm codomainNorm A
  · intro A
    constructor
    · intro hA
      -- The zero induced norm forces every matrix-vector product to vanish; test on basis vectors.
      apply Matrix.ext
      intro i j
      let e : Fin n → ℝ := Pi.single j 1
      have hMulVecNorm :
          codomainNorm (A *ᵥ e) ≤ inducedMatrixNorm domainNorm codomainNorm A * domainNorm e :=
        inducedMatrixNorm_mulVec_le domainNorm codomainNorm A e
      have hMulVecEqZeroNorm : codomainNorm (A *ᵥ e) = 0 := by
        refine le_antisymm ?_ (IsVectorNorm.nonneg (f := codomainNorm) _)
        simpa [hA] using hMulVecNorm
      have hMulVecEqZero : A *ᵥ e = 0 :=
        (IsVectorNorm.eq_zero_iff (f := codomainNorm) _).1 hMulVecEqZeroNorm
      have hEntry : (A *ᵥ e) i = 0 := by
        simp [hMulVecEqZero]
      simpa [e, Matrix.mulVec_single_one] using hEntry
    · intro hA
      -- The zero matrix has every matrix-vector product equal to zero, so the supremum is `0`.
      subst hA
      refine le_antisymm ?_ (inducedMatrixNorm_nonneg domainNorm codomainNorm 0)
      refine inducedMatrixNorm_le_of_mulVec_bound
        domainNorm codomainNorm (A := 0) (C := 0) le_rfl ?_
      intro x
      simp [Matrix.zero_mulVec, IsVectorNorm.map_zero (f := codomainNorm) inferInstance]
  · intro α A
    have hSmulUpper : ∀ (β : ℝ) (M : Matrix (Fin m) (Fin n) ℝ),
        inducedMatrixNorm domainNorm codomainNorm (β • M) ≤
          |β| * inducedMatrixNorm domainNorm codomainNorm M := by
      intro β M
      refine inducedMatrixNorm_le_of_mulVec_bound domainNorm codomainNorm (A := β • M)
        (C := |β| * inducedMatrixNorm domainNorm codomainNorm M)
        (mul_nonneg (abs_nonneg β) (inducedMatrixNorm_nonneg domainNorm codomainNorm M)) ?_
      intro x
      -- Pointwise scalar homogeneity reduces the new matrix-vector ratio to the old one.
      calc
        codomainNorm ((β • M) *ᵥ x)
            = codomainNorm (β • (M *ᵥ x)) := by rw [Matrix.smul_mulVec]
        _ = |β| * codomainNorm (M *ᵥ x) := by simpa using IsVectorNorm.smul_eq β (M *ᵥ x)
        _ ≤ |β| * (inducedMatrixNorm domainNorm codomainNorm M * domainNorm x) := by
              gcongr
              exact inducedMatrixNorm_mulVec_le domainNorm codomainNorm M x
        _ = (|β| * inducedMatrixNorm domainNorm codomainNorm M) * domainNorm x := by ring
    have hUpper :
        inducedMatrixNorm domainNorm codomainNorm (α • A) ≤
          |α| * inducedMatrixNorm domainNorm codomainNorm A :=
      hSmulUpper α A
    by_cases hα : α = 0
    · -- The zero scalar case collapses to the zero matrix.
      refine le_antisymm hUpper ?_
      simpa [hα] using
        (inducedMatrixNorm_nonneg domainNorm codomainNorm (0 : Matrix (Fin m) (Fin n) ℝ))
    · have hBack :
          inducedMatrixNorm domainNorm codomainNorm A ≤
            |α⁻¹| * inducedMatrixNorm domainNorm codomainNorm (α • A) := by
        simpa [smul_smul, hα, inv_mul_cancel₀] using
          (hSmulUpper α⁻¹ (α • A))
      have hLower :
          |α| * inducedMatrixNorm domainNorm codomainNorm A ≤
            inducedMatrixNorm domainNorm codomainNorm (α • A) := by
        have hMul :=
          mul_le_mul_of_nonneg_left hBack (abs_nonneg α)
        have hAbsNe : |α| ≠ 0 := abs_ne_zero.mpr hα
        have hAbsInv : |α| * |α|⁻¹ = 1 := by
          field_simp [hAbsNe]
        calc
          |α| * inducedMatrixNorm domainNorm codomainNorm A
              ≤ |α| * (|α⁻¹| * inducedMatrixNorm domainNorm codomainNorm (α • A)) := hMul
          _ = (|α| * |α|⁻¹) * inducedMatrixNorm domainNorm codomainNorm (α • A) := by
                rw [abs_inv]
                ring
          _ = inducedMatrixNorm domainNorm codomainNorm (α • A) := by rw [hAbsInv, one_mul]
      exact le_antisymm hUpper hLower
  · intro A B
    -- Bound the sum pointwise and then re-enter through the raw supremum bound lemma.
    refine inducedMatrixNorm_le_of_mulVec_bound domainNorm codomainNorm (A := A + B)
      (C := inducedMatrixNorm domainNorm codomainNorm A +
        inducedMatrixNorm domainNorm codomainNorm B)
      (add_nonneg
        (inducedMatrixNorm_nonneg domainNorm codomainNorm A)
        (inducedMatrixNorm_nonneg domainNorm codomainNorm B)) ?_
    intro x
    calc
      codomainNorm ((A + B) *ᵥ x) = codomainNorm (A *ᵥ x + B *ᵥ x) := by rw [Matrix.add_mulVec]
      _ ≤ codomainNorm (A *ᵥ x) + codomainNorm (B *ᵥ x) :=
            IsVectorNorm.add_le (f := codomainNorm) _ _
      _ ≤ inducedMatrixNorm domainNorm codomainNorm A * domainNorm x +
            inducedMatrixNorm domainNorm codomainNorm B * domainNorm x := by
              gcongr
              · exact inducedMatrixNorm_mulVec_le domainNorm codomainNorm A x
              · exact inducedMatrixNorm_mulVec_le domainNorm codomainNorm B x
      _ = (inducedMatrixNorm domainNorm codomainNorm A +
            inducedMatrixNorm domainNorm codomainNorm B) * domainNorm x := by ring

/-- The identity matrix has induced norm `1` with respect to a
vector norm. -/
theorem inducedMatrixNorm_one {n : ℕ}
    [Nonempty (Fin n)] (vectorNorm : (Fin n → ℝ) → ℝ) [IsVectorNorm vectorNorm] :
    inducedMatrixNorm vectorNorm vectorNorm (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  classical
  -- Rewrite to the raw ratio supremum and show the ratio set is exactly `{1}`.
  rw [inducedMatrixNorm_eq_sSup_ratio]
  let i0 : Fin n := Classical.choice ‹Nonempty (Fin n)›
  let x0 : Fin n → ℝ := Pi.single i0 1
  have hx0_ne : x0 ≠ 0 := by
    intro hx0
    have hEval := congrArg (fun f => f i0) hx0
    simp [x0] at hEval
  have hx0_norm_ne : vectorNorm x0 ≠ 0 := by
    intro h0
    exact hx0_ne ((IsVectorNorm.eq_zero_iff (f := vectorNorm) x0).1 h0)
  have hone_mem :
      1 ∈ {r | ∃ x : Fin n → ℝ, x ≠ 0 ∧
        r = vectorNorm ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) / vectorNorm x} := by
    refine ⟨x0, hx0_ne, ?_⟩
    rw [one_mulVec]
    field_simp [hx0_norm_ne]
  have hsubset :
      {r | ∃ x : Fin n → ℝ, x ≠ 0 ∧
        r = vectorNorm ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) / vectorNorm x} ⊆ {1} := by
    intro r hr
    rcases hr with ⟨x, hx_ne, rfl⟩
    rw [Set.mem_singleton_iff, one_mulVec]
    have hx_norm_ne : vectorNorm x ≠ 0 := by
      intro h0
      exact hx_ne ((IsVectorNorm.eq_zero_iff (f := vectorNorm) x).1 h0)
    field_simp [hx_norm_ne]
  have hEq :
      {r | ∃ x : Fin n → ℝ, x ≠ 0 ∧
        r = vectorNorm ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) / vectorNorm x} = {1} := by
    refine Set.Subset.antisymm hsubset ?_
    rintro r rfl
    exact hone_mem
  rw [hEq]
  exact csSup_singleton 1
