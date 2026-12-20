/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
Integration reference: https://github.com/scottnarmstrong/DeGiorgi
-/

import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.WeakFormulation.SmoothTests

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
/-- A square-integrable weak divergence evaluates the divergence-form RHS on
an `H₀¹` test as its scalar `L²` pairing with that test. -/
theorem weakProblemRHSOfField_eq_integral
    {Ω : Set E} (hΩ : IsOpen Ω)
    {F : E → E} (hF : MemLp F 2 (volume.restrict Ω))
    {g : E → ℝ} (hg : MemLp g 2 (volume.restrict Ω))
    (hdiv : HasWeakDiv g F Ω)
    {v : E → ℝ} (hv0 : MemH01 v Ω) :
    weakProblemRHSOfField (Ω := Ω) F v = ∫ x in Ω, g x * v x := by
  let μ : Measure E := volume.restrict Ω
  rcases hv0.2 with ⟨hw, φ, hφ_smooth, hφ_cpt, hφ_sub, hφ_fun, hφ_grad⟩
  let hφtest : ∀ n : ℕ, IsSmoothTestOn Ω (φ n) := fun n =>
    ⟨hφ_smooth n, hφ_cpt n, hφ_sub n⟩
  let hφw : ∀ n : ℕ, MemW1pWitness 2 (φ n) Ω := fun n =>
    smoothTestWitness hΩ (hφtest n)
  have hv : TendstoInLp 2 μ φ v :=
    tendstoInLp_iff_tendsto_eLpNorm.mpr ⟨fun n => (hφw n).memLp, hw.memLp, hφ_fun⟩
  have hd : TendstoInLp 2 μ (fun n => smoothGradField (φ n)) hw.weakGrad := by
    refine TendstoInLp.of_eval_piLp fun i => tendstoInLp_iff_tendsto_eLpNorm.mpr ?_
    exact ⟨fun n => (hφw n).weakGrad_component_memLp i, hw.weakGrad_component_memLp i, hφ_grad i⟩
  have hleft := ((TendstoInLp.const hF).integral_bilinear hd (innerSL ℝ)).neg
  have hright := (TendstoInLp.const hg).integral_mul hv
  rw [weakProblemRHSOfField_eq_of_memH01 hΩ hv0 hw]
  exact tendsto_nhds_unique (hleft.congr' (.of_forall fun n =>
    (congrArg Neg.neg ((hasWeakDiv_iff_integral_inner_smoothGradField.mp hdiv) _
      (hφtest n))).trans (neg_neg _))) hright

theorem EllipticCoeff.memLp_matMulE
    {Omega : Set E} (A : EllipticCoeff d Omega)
    {p : ℝ≥0∞} {F : E → E} (hF : MemLp F p (volume.restrict Omega)) :
    MemLp (fun x => matMulE (A.a x) (F x)) p (volume.restrict Omega) := by
  have hentry : ∀ i j : Fin d, MemLp (fun x => A.a x i j) ⊤ (volume.restrict Omega) := by
    intro i j
    refine memLp_top_of_bound (A.measurable_apply i j).aestronglyMeasurable A.Λ ?_
    filter_upwards [A.mixed_bound] with x hx
    simpa [PiLp.inner_apply, matMulE_apply, Matrix.mulVec, dotProduct] using
      hx (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
  refine MemLp.of_eval_piLp ?_
  intro i
  simpa only [matMulE_apply, Matrix.mulVec, dotProduct] using
    memLp_finsetSum Finset.univ (fun j _ => (hentry i j).fun_mul (hF.eval_piLp j))

theorem bilinFormOfCoeff_eq_integral_iff_hasWeakDiv
    {Omega : Set E} (hOmega : IsOpen Omega)
    {A : EllipticCoeff d Omega} {u f : E → ℝ}
    (hu : MemW1pWitness 2 u Omega) (hf : MemLp f 2 (volume.restrict Omega)) :
    (∀ v, MemH01 v Omega → ∀ hv : MemW1pWitness 2 v Omega,
      bilinFormOfCoeff A hu hv = ∫ x in Omega, f x * v x) ↔
      HasWeakDiv (fun x => -f x) (fun x => matMulE (A.a x) (hu.weakGrad x)) Omega := by
  constructor
  · intro hweak phi hphi hphi_cpt hphi_sub
    let htest : IsSmoothTestOn Omega phi := ⟨hphi, hphi_cpt, hphi_sub⟩
    have h := hweak phi (smoothTest_memH01 hOmega htest) (smoothTestWitness hOmega htest)
    simpa [bilinFormOfCoeff, bilinFormIntegrandOfCoeff, PiLp.inner_apply,
      smoothTestWitness, smoothGradField, neg_mul, integral_neg, mul_comm] using! h
  · intro hdiv v hv0 hv
    have h := weakProblemRHSOfField_eq_integral hOmega
      (A.memLp_matMulE hu.weakGrad_memLp) hf.neg hdiv hv0
    rw [weakProblemRHSOfField_eq_of_memH01 hOmega hv0 hv] at h
    simpa [divergenceRHSOfField, divergenceRHSIntegrandOfField, bilinFormOfCoeff,
      bilinFormIntegrandOfCoeff, neg_mul, integral_neg] using congrArg Neg.neg h

end DeGiorgi
