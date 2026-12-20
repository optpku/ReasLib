/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import ReasLib.Analysis.ODE.Gronwall.Interval

/-! # Uniqueness along a reference integral curve -/

public section

open Set Filter Function
open scoped Topology

namespace IsIntegralCurveOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : ℝ → E} {v : ℝ → E → E} {J : Set ℝ} {t₀ : ℝ}

/-- Local Lipschitz control along the first trajectory suffices for uniqueness.
Neighborhoods are relative to the time interval, which may include either endpoint. -/
theorem eqOn_of_locallyLipschitz_along
    (hf : IsIntegralCurveOn f v J) (hg : IsIntegralCurveOn g v J)
    (hJ : OrdConnected J) (ht₀ : t₀ ∈ J) (he : f t₀ = g t₀)
    (hv : ∀ t ∈ J, ∃ K, ∃ V ∈ 𝓝[J ×ˢ (univ : Set E)] (t, f t),
      LipschitzOnWith K (uncurry v) V) : EqOn f g J := by
  apply ODE.eqOn_of_local_deriv_bound hJ ht₀ hf hg he
  intro x hx hxg
  obtain ⟨K, V, hV, hL⟩ := hv x hx
  have hgraph {y : ℝ → E} (hy : IsIntegralCurveOn y v J) (h : f x = y x) :
      ∀ᶠ t in 𝓝[J] x, (t, y t) ∈ V := by
    have ht := (continuousWithinAt_id.prodMk (hy.continuousOn x hx)).tendsto_nhdsWithin
      (t := J ×ˢ (univ : Set E)) (fun _ hs => ⟨hs, mem_univ _⟩)
    exact ht (by simpa only [h, id_eq] using hV)
  refine ⟨K, ?_⟩
  filter_upwards [hgraph hf rfl, hgraph hg hxg] with t htf htg
  rw [← dist_eq_norm, ← dist_eq_norm]
  simpa only [uncurry_apply_pair, Prod.dist_eq, dist_self, max_eq_right dist_nonneg] using
    hL.dist_le_mul (x := (t, f t)) htf (y := (t, g t)) htg

/-- The vector field only has to be C¹ at points of the reference graph. -/
theorem eqOn_of_contDiffAt_along
    (hf : IsIntegralCurveOn f v J) (hg : IsIntegralCurveOn g v J)
    (hJ : OrdConnected J) (ht₀ : t₀ ∈ J) (he : f t₀ = g t₀)
    (hv : ∀ t ∈ J, ContDiffAt ℝ 1 (uncurry v) (t, f t)) : EqOn f g J := by
  refine hf.eqOn_of_locallyLipschitz_along hg hJ ht₀ he fun t ht => ?_
  obtain ⟨K, V, hV, hL⟩ := (hv t ht).exists_lipschitzOnWith
  exact ⟨K, V, mem_nhdsWithin_of_mem_nhds hV, hL⟩

end IsIntegralCurveOn
