/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Analysis.InnerProductSpace.HeatSemigroup
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.QuasiLinear.Semigroup.DuhamelMap

noncomputable section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace InnerProductSpace BigOperators ENNReal

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic

open DifferentialGeometry.Analysis.Parabolic.QuasiLinear

variable {ι : Type*} {X : Type*} [NormedAddCommGroup X]
  [InnerProductSpace ℝ X] [CompleteSpace X]

def abstractSpectralBoundedC0Semigroup (b : HilbertBasis ι ℝ X)
    {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) : BoundedC0Semigroup X where
  toFun := HilbertBasis.heatSemigroup b hlam
  apply_zero := HilbertBasis.heatSemigroup_zero b hlam
  apply_add := fun _ _ ht hs => HilbertBasis.heatSemigroup_add b hlam ht hs
  opNorm_le_one := fun t _ => HilbertBasis.heatSemigroup_opNorm_le_one b hlam t
  continuousOn_apply := HilbertBasis.heatSemigroup_continuousOn b hlam

omit [CompleteSpace X] in
@[simp] theorem abstractSpectralBoundedC0Semigroup_apply
    (b : HilbertBasis ι ℝ X) {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (t : ℝ) :
    abstractSpectralBoundedC0Semigroup b hlam t =
      HilbertBasis.heatSemigroup b hlam t :=
  rfl

def abstractSpectralDuhamel (b : HilbertBasis ι ℝ X)
    {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) (u₀ : X) (F : ℝ → X)
    (t : ℝ) : X :=
  duhamel (abstractSpectralBoundedC0Semigroup b hlam) u₀ F t

/-- Joint eigenvectors of a self-adjoint semigroup induce dual modes. -/
theorem eigenfunctional_inner_of_isSelfAdjoint (S : BoundedC0Semigroup X)
    (hS : ∀ t : ℝ, IsSelfAdjoint (S t)) {a : ℝ} {v : X}
    (hv : ∀ t : ℝ, 0 ≤ t → S t v = Real.exp (-a * t) • v) :
    S.IsEigenfunctional (innerSL (𝕜 := ℝ) v) a := by
  intro t ht w
  simp only [innerSL_apply_apply]
  rw [← (hS t).isSymmetric.apply_clm v w, hv t ht, real_inner_smul_left]

omit [CompleteSpace X] in
theorem eigenfunctional_inner_basis (b : HilbertBasis ι ℝ X)
    {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) (i : ι) :
    (abstractSpectralBoundedC0Semigroup b hlam).IsEigenfunctional
      (innerSL (𝕜 := ℝ) (b i)) (lam i) :=
  fun _ ht v => b.heatSemigroup_inner_apply hlam ht v i

theorem abstractSpectralDuhamel_repr_apply
    (b : HilbertBasis ι ℝ X) {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (u₀ : X) {F : ℝ → X} (hF : Continuous F) {t : ℝ} (ht : 0 ≤ t)
    (i : ι) :
    (b.repr (abstractSpectralDuhamel b hlam u₀ F t) : ι → ℝ) i =
      Real.exp (-(lam i) * t) * (b.repr u₀ : ι → ℝ) i +
        ∫ τ in (0 : ℝ)..t,
          Real.exp (-(lam i) * (t - τ)) * (b.repr (F τ) : ι → ℝ) i := by
  simpa only [b.repr_apply_apply, innerSL_apply_apply] using!
    (eigenfunctional_inner_basis b hlam i).apply_duhamel u₀ ht hF.continuousOn

theorem abstractSpectralDuhamel_hasDerivAt_repr_apply
    (b : HilbertBasis ι ℝ X) {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (u₀ : X) {F : ℝ → X} (hF : Continuous F) {t : ℝ} (ht : 0 < t)
    (i : ι) :
    HasDerivAt
      (fun s : ℝ =>
        (b.repr (abstractSpectralDuhamel b hlam u₀ F s) : ι → ℝ) i)
      (-(lam i) *
          (b.repr (abstractSpectralDuhamel b hlam u₀ F t) : ι → ℝ) i +
        (b.repr (F t) : ι → ℝ) i) t := by
  simpa only [b.repr_apply_apply, innerSL_apply_apply] using!
    (eigenfunctional_inner_basis b hlam i).hasDerivAt_apply_duhamel u₀ isOpen_univ
      hF.continuousOn (t := t) ⟨ht, subset_univ _⟩

end Parabolic
end Analysis
end DifferentialGeometry

end
