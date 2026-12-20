/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/

module

public import ReasLib.Analysis.Complex.Phase
public import ReasLib.Analysis.Matrix.OrthonormalBasis
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Complex coordinate Householder reflections

A phase-adjusted target on a chosen coordinate determines a Householder
reflection and a reflected orthonormal basis whose adjoint matrix sends the
input vector to that target.
-/

@[expose] public section

universe u

namespace EuclideanSpace

open Matrix MatDecompFormal.Instances
open scoped InnerProductSpace

/-- The target on coordinate `j` has the norm of `x` and the phase of its `j`th coordinate. -/
noncomputable def householderTarget
    {ι : Type u} [Fintype ι]
    (j : ι) (x : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  (Complex.phaseFactor (x j) * (‖x‖ : ℂ)) •
    EuclideanSpace.basisFun ι ℂ j

private lemma householder_inner_add_sub_zero
    {ι : Type u} [Fintype ι]
    (j : ι) (x : EuclideanSpace ℂ ι) :
    ⟪x + householderTarget j x, x - householderTarget j x⟫_ℂ = 0 := by
  let e : EuclideanSpace ℂ ι := EuclideanSpace.basisFun ι ℂ j
  let a : ℂ := x j
  let n : ℂ := (‖x‖ : ℂ)
  let p : ℂ := Complex.phaseFactor a
  have htarget : householderTarget j x = (p * n) • e := by
    simp [householderTarget, e, a, n, p]
  have he_left : ⟪e, x⟫_ℂ = a := by
    exact EuclideanSpace.basisFun_inner ι ℂ x j
  have he_right : ⟪x, e⟫_ℂ = star a := by
    have h0 : star ⟪x, e⟫_ℂ = a := by
      exact (inner_conj_symm (𝕜 := ℂ) e x).trans he_left
    have h1 := congrArg star h0
    simpa using h1
  have hpe : p * star a = (‖a‖ : ℂ) := by
    simpa [p, a] using Complex.phaseFactor_mul_star a
  have hsp : star p * a = (‖a‖ : ℂ) := by
    simpa [p, a] using Complex.star_phaseFactor_mul a
  have hpp : star p * p = 1 := by
    simpa [p, a] using Complex.star_phaseFactor_mul_self a
  have hen : ‖e‖ = 1 := by simp [e]
  have hnstar : star n = n := by simp [n]
  have hpstar : star (p * n) = star p * n := by rw [star_mul, hnstar, mul_comm]
  rw [htarget]
  simp only [inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right,
    starRingEnd_apply, he_left, he_right, hpstar]
  rw [inner_self_eq_one_of_norm_eq_one (𝕜 := ℂ) hen, mul_one, inner_self_eq_norm_sq_to_K]
  calc
    n ^ 2 + star p * n * a - p * n * (star a + star p * n)
        = n ^ 2 + n * (star p * a) - n * (p * star a) -
            (star p * p) * n ^ 2 := by ring
    _ = 0 := by rw [hsp, hpe, hpp]; ring

/-- The complex Householder reflection across the orthogonal complement of the line
through the difference of `x` and its phase-adjusted target on coordinate `j`. -/
noncomputable def householderReflection
    {ι : Type u} [Fintype ι]
    (j : ι) (x : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
  Submodule.reflection (ℂ ∙ (x - householderTarget j x))ᗮ

/-- The Householder reflection sends `x` to its phase-adjusted target on coordinate `j`. -/
lemma householderReflection_apply
    {ι : Type u} [Fintype ι]
    (j : ι) (x : EuclideanSpace ℂ ι) :
    householderReflection j x x =
      householderTarget j x := by
  set R : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
    householderReflection j x
  suffices R x + R x = householderTarget j x + householderTarget j x by
    apply smul_right_injective (EuclideanSpace ℂ ι) (show (2 : ℂ) ≠ 0 by norm_num)
    simpa [two_smul] using this
  have hdiff : R (x - householderTarget j x) =
      -(x - householderTarget j x) := by
    simpa [R, householderReflection] using
      (Submodule.reflection_orthogonalComplement_singleton_eq_neg
        (𝕜 := ℂ) (x - householderTarget j x))
  have hsum : R (x + householderTarget j x) =
      x + householderTarget j x := by
    dsimp [R, householderReflection]
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    exact householder_inner_add_sub_zero j x
  convert congr_arg₂ (· + ·) hsum hdiff using 1
  · simp
  · abel

/-- Orthonormal basis obtained by applying the Householder reflection to the standard basis. -/
noncomputable def householderBasis
    {ι : Type u} [Fintype ι]
    (j : ι) (x : EuclideanSpace ℂ ι) :
    OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι) :=
  (EuclideanSpace.basisFun ι ℂ).map (householderReflection j x)

/-- The adjoint of the reflected basis matrix sends the coordinates of `x` to
the coordinates of its phase-adjusted Householder target on axis `j`. -/
lemma householderBasis_conjTranspose_mulVec
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    (j : ι) (x : EuclideanSpace ℂ ι) :
    (matrixOfOrthonormalBasis (householderBasis j x))ᴴ *ᵥ x.ofLp =
      (householderTarget j x).ofLp := by
  ext i
  rw [conjTranspose_matrixOfOrthonormalBasis_mulVec_apply
    (householderBasis j x) x i]
  calc
    ⟪householderBasis j x i, x⟫_ℂ =
        ⟪EuclideanSpace.basisFun ι ℂ i, householderReflection j x x⟫_ℂ := by
      simpa [householderBasis, householderReflection, Submodule.reflection_symm] using
        (LinearIsometryEquiv.inner_map_eq_flip (householderReflection j x)
          (EuclideanSpace.basisFun ι ℂ i) x)
    _ = ⟪EuclideanSpace.basisFun ι ℂ i, householderTarget j x⟫_ℂ := by
      rw [householderReflection_apply]
    _ = (householderTarget j x).ofLp i := by
      rw [EuclideanSpace.basisFun_inner]

/-- The phase-adjusted target on coordinate `j` vanishes at every other coordinate. -/
lemma householderTarget_apply_of_ne
    {ι : Type u} [Fintype ι] [DecidableEq ι] {i j : ι}
    (x : EuclideanSpace ℂ ι) (hi : i ≠ j) :
    (householderTarget j x).ofLp i = 0 := by
  have hsingle : (basisFun ι ℂ j).ofLp i = 0 := by
    rw [basisFun_apply]
    exact PiLp.single_eq_of_ne (p := 2) (β := fun _ => ℂ) hi 1
  change (Complex.phaseFactor (x j) * (‖x‖ : ℂ)) * (basisFun ι ℂ j).ofLp i = 0
  rw [hsingle, mul_zero]

end EuclideanSpace
