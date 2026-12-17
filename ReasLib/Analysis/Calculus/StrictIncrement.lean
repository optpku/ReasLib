/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Asymptotics.Lemmas

/-! # Strict differentiation along moving base points

Both endpoints may move. The estimates also hold on indices where the step vanishes.
-/

public section

open Asymptotics Filter Topology

variable {𝕜 E F α : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {l : Filter α} {x d : α → E} {a : E} {f : E → F} {D : E →L[𝕜] F}

/-- The strict derivative approximates the increment at the scale of the step. -/
theorem HasStrictFDerivAt.isLittleO_step (hf : HasStrictFDerivAt f D a)
    (hx : Tendsto x l (𝓝 a)) (hd : Tendsto d l (𝓝 0)) :
    (fun k ↦ f (x k + d k) - f (x k) - D (d k)) =o[l] d := by
  have hy : Tendsto (fun k ↦ x k + d k) l (𝓝 a) := by simpa using hx.add hd
  simpa only [Function.comp_def, add_sub_cancel_left] using
    hf.isLittleO.comp_tendsto (hy.prodMk_nhds hx)

/-- A vanishing scalar times a backward increment is negligible at the step scale. -/
theorem HasStrictFDerivAt.smul_sub_isLittleO_step (hf : HasStrictFDerivAt f D a)
    (hx : Tendsto x l (𝓝 a)) (hd : Tendsto d l (𝓝 0))
    {c : α → 𝕜} (hc : Tendsto c l (𝓝 0)) :
    (fun k ↦ c k • (f (x k) - f (x k + d k))) =o[l] d := by
  have hy : Tendsto (fun k ↦ x k + d k) l (𝓝 a) := by simpa using hx.add hd
  have hbig : (fun k ↦ f (x k) - f (x k + d k)) =O[l] d := by
    simpa only [Function.comp_def, add_sub_cancel_left, neg_sub] using
      (hf.isBigO_sub.comp_tendsto (hy.prodMk_nhds hx)).neg_left
  simpa only [one_smul] using ((isLittleO_one_iff 𝕜).2 hc).smul_isBigO hbig
