/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.RadialIntegral.Basic
import ReasLib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations

universe u v

noncomputable section

open MeasureTheory Set

namespace DifferentialGeometry.Integral

section NormedDomain

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem continuousOn_radialIntegrand (k : ℕ) {f : E → F} {U : Set E}
    (hstar : StarConvex ℝ 0 U) (hf : ContinuousOn f U) :
    ContinuousOn (fun p : E × ℝ => p.2 ^ k • f (p.2 • p.1)) (U ×ˢ uIcc (0 : ℝ) 1) := by
  rw [uIcc_of_le zero_le_one]
  exact (continuousOn_snd.pow k).smul
    (hf.comp (continuousOn_snd.smul continuousOn_fst)
      (fun _ hp => hstar.smul_mem hp.1 hp.2.1 hp.2.2))

theorem continuousOn_radialIntegral (k : ℕ) {f : E → F} {U : Set E}
    (hstar : StarConvex ℝ 0 U) (hf : ContinuousOn f U) :
    ContinuousOn (radialIntegral k f) U := by
  exact intervalIntegral.continuousOn (a := 0) (b := 1) (f := fun v s => s ^ k • f (s • v))
    (continuousOn_radialIntegrand k hstar hf)

theorem hasFDerivAt_radialIntegral (k : ℕ) {f : E → F} {U : Set E}
    (hU : IsOpen U) (hstar : StarConvex ℝ 0 U) (hf : ContDiffOn ℝ 1 f U)
    {x : E} (hx : x ∈ U) :
    HasFDerivAt (radialIntegral k f) (radialIntegral (k + 1) (fderiv ℝ f) x) x := by
  apply intervalIntegral.hasFDerivAt_of_continuousOn (a := 0) (b := 1)
    (f := fun v s => s ^ k • f (s • v)) (D := fun v s => s ^ (k + 1) • fderiv ℝ f (s • v)) hU
    (continuousOn_radialIntegrand k hstar hf.continuousOn)
    (continuousOn_radialIntegrand (k + 1) hstar (hf.continuousOn_fderiv_of_isOpen hU le_rfl)) _ hx
  intro v hv s hs
  rw [uIcc_of_le zero_le_one] at hs
  have hm := hstar.smul_mem hv hs.1 hs.2
  have hfv := (hf.differentiableOn one_ne_zero _ hm).differentiableAt (hU.mem_nhds hm)
  have hd := (hfv.hasFDerivAt.comp v ((hasFDerivAt_id v).const_smul s)).const_smul (s ^ k)
  convert hd using 1 <;> try rfl
  ext w
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_smul,
    smul_smul, pow_succ]

theorem fderiv_radialIntegral (k : ℕ) {f : E → F} {U : Set E}
    (hU : IsOpen U) (hstar : StarConvex ℝ 0 U) (hf : ContDiffOn ℝ 1 f U)
    {x : E} (hx : x ∈ U) :
    fderiv ℝ (radialIntegral k f) x = radialIntegral (k + 1) (fderiv ℝ f) x :=
  (hasFDerivAt_radialIntegral k hU hstar hf hx).fderiv

end NormedDomain

theorem contDiffOn_radialIntegral_joint
    {P E F : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : ℕ∞) (k : ℕ) {S : Set P} {U : Set E} (hS : IsOpen S) (hU : IsOpen U)
    (hstar : StarConvex ℝ 0 U) {f : P → E → F}
    (hf : ContDiffOn ℝ n (Function.uncurry f) (S ×ˢ U)) :
    ContDiffOn ℝ n (fun p : P × E => radialIntegral k (f p.1) p.2) (S ×ˢ U) := by
  let A : (P × E) × ℝ → P × E := fun z => (z.1.1, z.2 • z.1.2)
  let Ω := A ⁻¹' (S ×ˢ U)
  have hA : ContDiff ℝ n A := by fun_prop
  have hΩ : IsOpen Ω := (hS.prod hU).preimage hA.continuous
  have hsub : (S ×ˢ U) ×ˢ Icc (0 : ℝ) 1 ⊆ Ω := by
    intro z hz
    exact ⟨hz.1.1, hstar.smul_mem hz.1.2 hz.2.1 hz.2.2⟩
  have hint : ContDiffOn ℝ n
      (fun z : (P × E) × ℝ => z.2 ^ k • f z.1.1 (z.2 • z.1.2)) Ω := by
    exact (contDiffOn_snd.pow k).smul (hf.comp hA.contDiffOn (fun _ hz => hz))
  exact intervalIntegral.contDiffOn (a := 0) (b := 1) hint (hS.prod hU) hΩ
    (by rw [uIcc_of_le zero_le_one]; exact hsub)

theorem contDiffOn_radialIntegral
    {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : ℕ∞) (k : ℕ) {f : E → F} {U : Set E} (hU : IsOpen U)
    (hstar : StarConvex ℝ 0 U) (hf : ContDiffOn ℝ n f U) :
    ContDiffOn ℝ n (radialIntegral k f) U := by
  have hF : ContDiffOn ℝ n (Function.uncurry (fun (_ : ℝ) => f)) (univ ×ˢ U) :=
    hf.comp contDiffOn_snd (fun _ hp => hp.2)
  exact (contDiffOn_radialIntegral_joint n k isOpen_univ hU hstar hF).comp
    (contDiffOn_const.prodMk contDiffOn_id) (fun x hx => ⟨mem_univ (0 : ℝ), hx⟩)

end DifferentialGeometry.Integral
