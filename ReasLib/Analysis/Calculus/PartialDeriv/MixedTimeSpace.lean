/-
Source: https://github.com/openai/math
-/

/- Adapted from openai/math, lean/OAI/MathematicalPhysics/NavierStokes/ForcedComputation/Flow/FlowMixedPartials.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
module

public import ReasLib.Analysis.Calculus.Deriv.LinearMap
public import ReasLib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

namespace ReasLib.TimeSpace

open Filter
open scoped ContDiff Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative in the space variable is the joint derivative applied to a spatial vector. -/
theorem spaceDerivative_eq {G : ℝ × E → F} (hG : ContDiff ℝ ∞ G)
    (t : ℝ) (x v : E) :
    fderiv ℝ (fun y => G (t, y)) x v = fderiv ℝ G (t, x) (0, v) := by
  exact congrArg (fun A : E →L[ℝ] F => A v)
    (hG.differentiable (by simp) (t, x)).fderiv_prodMk_right

/-- The time derivative is the joint derivative applied to the unit time vector. -/
theorem timeDerivative_eq {G : ℝ × E → F} (hG : ContDiff ℝ ∞ G)
    (t : ℝ) (x : E) :
    deriv (fun s => G (s, x)) t = fderiv ℝ G (t, x) (1, 0) := by
  exact ((hG.differentiable (by simp) (t, x)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))).deriv

/-- The spatial derivative in a fixed direction depends smoothly on time and position. -/
theorem spaceDerivative_smooth {G : ℝ × E → F} (hG : ContDiff ℝ ∞ G) (v : E) :
    ContDiff ℝ ∞ (fun p : ℝ × E => fderiv ℝ (fun y => G (p.1, y)) p.2 v) := by
  refine contDiff_iff_contDiffAt.mpr fun _ => ?_
  exact (hG.contDiffAt.fderiv_prodMk_right (k := ∞) (by simp)).clm_apply contDiffAt_const

/-- Time differentiation commutes with the full spatial Fréchet derivative
for a twice continuously differentiable map. The differentiability hypothesis
is local, and the spatial operator can act on a normed space of any dimension. -/
theorem hasDerivAt_fderiv_right {G : ℝ × E → F} {t : ℝ} {x : E}
    (h : ContDiffAt ℝ 2 G (t, x)) :
    HasDerivAt (fun s => fderiv ℝ (fun y => G (s, y)) x)
      (fderiv ℝ (fun y => deriv (fun s => G (s, y)) t) x) t := by
  have hd : ∀ᶠ p in 𝓝 (t, x), DifferentiableAt ℝ G p :=
    (h.eventually (by simp)).mono fun _ hp => hp.differentiableAt (by simp)
  have ht : (fun y => deriv (fun s => G (s, y)) t) =ᶠ[𝓝 x]
      fun y => fderiv ℝ G (t, y) (1, 0) := by
    filter_upwards [(continuousAt_const.prodMk_nhds continuousAt_id) hd] with y hy
    exact (hy.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))).deriv
  let L := (ContinuousLinearMap.compL ℝ E (ℝ × E) F).flip (ContinuousLinearMap.inr ℝ ℝ E)
  have hx : (fun s => fderiv ℝ (fun y => G (s, y)) x) =ᶠ[𝓝 t]
      fun s => L (fderiv ℝ G (s, x)) := by
    filter_upwards [(continuousAt_id.prodMk_nhds continuousAt_const) hd] with s hs
    exact hs.fderiv_prodMk_right
  have hD := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h₂ := (ContinuousLinearMap.apply ℝ F ((1 : ℝ), (0 : E))).hasFDerivAt.comp x
    (hD.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x))
  have ht' := (hD.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))).map_clm L
  refine (ht'.congr_of_eventuallyEq hx).congr_deriv ?_
  rw [ht.fderiv_eq]
  ext v
  exact (h.isSymmSndFDerivAt (by simp) (1, 0) (0, v)).trans
    (congrArg (fun A : E →L[ℝ] F => A v) h₂.fderiv).symm

/-- Time and a fixed spatial direction can also be interchanged locally. -/
theorem time_space_commute_at {G : ℝ × E → F} {t : ℝ} {x : E}
    (h : ContDiffAt ℝ 2 G (t, x)) (v : E) :
    HasDerivAt (fun s => fderiv ℝ (fun y => G (s, y)) x v)
      (fderiv ℝ (fun y => deriv (fun s => G (s, y)) t) x v) t :=
  (hasDerivAt_fderiv_right h).map_clm (ContinuousLinearMap.apply ℝ F v)

/-- For a smooth map, time differentiation commutes with differentiation in a spatial direction. -/
theorem time_space_commute {G : ℝ × E → F} (hG : ContDiff ℝ ∞ G)
    (t : ℝ) (x v : E) :
    HasDerivAt (fun s => fderiv ℝ (fun y => G (s, y)) x v)
      (fderiv ℝ (fun y => deriv (fun s => G (s, y)) t) x v) t := by
  exact time_space_commute_at (hG.contDiffAt.of_le (by simp)) v

end ReasLib.TimeSpace
