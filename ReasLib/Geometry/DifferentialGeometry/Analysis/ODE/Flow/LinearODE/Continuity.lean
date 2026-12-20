/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Analysis.ODE.Gronwall.Interval
import ReasLib.Topology.Compactness.Parameter
import ReasLib.Geometry.DifferentialGeometry.Analysis.ODE.Flow.LinearODE.GlobalExistence


noncomputable section

open Set Function Filter Metric Asymptotics Real
open scoped Topology NNReal ContDiff

namespace DifferentialGeometry
namespace Analysis
namespace ODE
namespace Flow

section JointContinuity

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

omit [CompleteSpace G] in
/-- Compare two solutions using only the residual of the second solution
in the first equation. The initial time can be anywhere in the interval. -/
theorem linearODE_gronwall
    {A₁ A₂ : ℝ → (G →L[ℝ] G)} {Z₁ Z₂ : ℝ → G} {α β h₀ t r K η : ℝ}
    (hc : h₀ ∈ Icc α β) (ht : t ∈ Icc α β)
    (hd₁ : ∀ s ∈ Icc α β, HasDerivAt Z₁ (A₁ s (Z₁ s)) s)
    (hd₂ : ∀ s ∈ Icc α β, HasDerivAt Z₂ (A₂ s (Z₂ s)) s)
    (hi : ‖Z₁ h₀ - Z₂ h₀‖ ≤ r)
    (hA : ∀ s ∈ Icc α β, ‖A₁ s‖ ≤ K)
    (he : ∀ s ∈ Icc α β, ‖(A₂ s - A₁ s) (Z₂ s)‖ ≤ η) :
    ‖Z₁ t - Z₂ t‖ ≤ gronwallBound r K η |t - h₀| := by
  refine norm_le_gronwallBound_of_hasDerivAt (f := fun s => Z₁ s - Z₂ s)
    (f' := fun s => A₁ s (Z₁ s) - A₂ s (Z₂ s)) hc ht
    (fun s hs => (hd₁ s hs).sub (hd₂ s hs)) hi ?_
  intro s hs
  rw [show A₁ s (Z₁ s) - A₂ s (Z₂ s) =
      A₁ s (Z₁ s - Z₂ s) - (A₂ s - A₁ s) (Z₂ s) by
    rw [map_sub, sub_apply]; abel]
  exact (norm_sub_le _ _).trans (add_le_add
    ((A₁ s).le_of_opNorm_le (hA s hs) _) (he s hs))

omit [CompleteSpace G] in
@[deprecated_arg hK_nn _hK_nn (since := "2026-12-15"),
  deprecated_arg hZ₁_cont _hZ₁_cont (since := "2026-12-15"),
  deprecated_arg hZ₂_cont _hZ₂_cont (since := "2026-12-15")]
theorem linearODE_gronwall_forward
    {A₁ A₂ : ℝ → (G →L[ℝ] G)} {Z₁ Z₂ : ℝ → G} {h₀ β K η : ℝ}
    (_hK_nn : 0 ≤ K)
    (_hZ₁_cont : ContinuousOn Z₁ (Icc h₀ β))
    (_hZ₂_cont : ContinuousOn Z₂ (Icc h₀ β))
    (hZ₁_deriv : ∀ t ∈ Icc h₀ β, HasDerivAt Z₁ (A₁ t (Z₁ t)) t)
    (hZ₂_deriv : ∀ t ∈ Icc h₀ β, HasDerivAt Z₂ (A₂ t (Z₂ t)) t)
    (hA₁_bd : ∀ t ∈ Icc h₀ β, ‖A₁ t‖ ≤ K)
    (hdiff_bd : ∀ t ∈ Icc h₀ β, ‖(A₂ t - A₁ t) (Z₂ t)‖ ≤ η)
    (t : ℝ) (ht : t ∈ Icc h₀ β) :
    ‖Z₁ t - Z₂ t‖ ≤ gronwallBound ‖Z₁ h₀ - Z₂ h₀‖ K η (t - h₀) := by
  simpa only [abs_of_nonneg (sub_nonneg.mpr ht.1)] using
    linearODE_gronwall (left_mem_Icc.mpr (ht.1.trans ht.2)) ht hZ₁_deriv hZ₂_deriv
      le_rfl hA₁_bd hdiff_bd

omit [CompleteSpace G] in
@[deprecated_arg hK_nn _hK_nn (since := "2026-12-15"),
  deprecated_arg hZ₁_cont _hZ₁_cont (since := "2026-12-15"),
  deprecated_arg hZ₂_cont _hZ₂_cont (since := "2026-12-15")]
theorem linearODE_gronwall_backward
    {A₁ A₂ : ℝ → (G →L[ℝ] G)} {Z₁ Z₂ : ℝ → G} {α h₀ K η : ℝ}
    (hαh₀ : α ≤ h₀) (_hK_nn : 0 ≤ K)
    (_hZ₁_cont : ContinuousOn Z₁ (Icc α h₀))
    (_hZ₂_cont : ContinuousOn Z₂ (Icc α h₀))
    (hZ₁_deriv : ∀ t ∈ Icc α h₀, HasDerivAt Z₁ (A₁ t (Z₁ t)) t)
    (hZ₂_deriv : ∀ t ∈ Icc α h₀, HasDerivAt Z₂ (A₂ t (Z₂ t)) t)
    (hA₁_bd : ∀ t ∈ Icc α h₀, ‖A₁ t‖ ≤ K)
    (hdiff_bd : ∀ t ∈ Icc α h₀, ‖(A₂ t - A₁ t) (Z₂ t)‖ ≤ η)
    (t : ℝ) (ht : t ∈ Icc α h₀) :
    ‖Z₁ t - Z₂ t‖ ≤ gronwallBound ‖Z₁ h₀ - Z₂ h₀‖ K η (h₀ - t) := by
  simpa only [abs_sub_comm t h₀, abs_of_nonneg (sub_nonneg.mpr ht.2)] using
    linearODE_gronwall (right_mem_Icc.mpr hαh₀) ht hZ₁_deriv hZ₂_deriv
      le_rfl hA₁_bd hdiff_bd

theorem linearODESolution_continuousOn
    {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {A : F → ℝ → (G →L[ℝ] G)} {h₀ : ℝ} {Z₀ : F → G}
    {a b : ℝ} (h₀_mem : h₀ ∈ Set.Ioo a b)
    {U : Set F} (hU : IsOpen U)
    (hA_cont : ContinuousOn (Function.uncurry A) (U ×ˢ Set.Ioo a b))
    (hZ₀_cont : ContinuousOn Z₀ U) :
    ContinuousOn
      (Function.uncurry (linearODESolution A a b h₀ Z₀))
      (U ×ˢ Set.Ioo a b) := by
  set Z : F → ℝ → G := linearODESolution A a b h₀ Z₀ with hZ_def
  have hZ_exists : ∀ x ∈ U, HasLinearODESolution A a b h₀ Z₀ x := fun x hx =>
    hasLinearODESolution_of_continuousOn h₀_mem hA_cont hx
  have hZ_deriv : ∀ x ∈ U, ∀ t ∈ Ioo a b, HasDerivAt (Z x) (A x t (Z x t)) t := by
    intro x hx t ht
    exact linearODESolution_hasDerivAt_of_hasSolution A a b h₀ Z₀ (hZ_exists x hx) ht
  have hZ_initial : ∀ x, Z x h₀ = Z₀ x := fun x => linearODESolution_initial A a b h₀ Z₀ x
  have hS_open : IsOpen (U ×ˢ Set.Ioo a b : Set (F × ℝ)) := hU.prod isOpen_Ioo
  refine IsOpen.continuousOn_iff hS_open |>.mpr ?_
  rintro ⟨x₀, t₀⟩ hp
  obtain ⟨hx₀U, ht₀⟩ := hp
  -- Work on a compact time interval containing the initial time and a
  -- neighborhood of the time at which continuity is being tested.
  obtain ⟨α, ha, hα⟩ := exists_between (lt_min ht₀.1 h₀_mem.1)
  obtain ⟨β, hβ, hb⟩ := exists_between (max_lt ht₀.2 h₀_mem.2)
  have hsub : Icc α β ⊆ Ioo a b := Icc_subset_Ioo ha hb
  have hc : h₀ ∈ Icc α β :=
    ⟨(lt_min_iff.mp hα).2.le, (max_lt_iff.mp hβ).2.le⟩
  have ht : Icc α β ∈ 𝓝 t₀ :=
    Icc_mem_nhds (lt_min_iff.mp hα).1 (max_lt_iff.mp hβ).1
  have hAt (s : ℝ) (hs : s ∈ Icc α β) :
      ContinuousAt (Function.uncurry A) (x₀, s) :=
    hA_cont.continuousAt (hS_open.mem_nhds ⟨hx₀U, hsub hs⟩)
  obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (Icc α β)).exists_bound_of_continuousOn
    ((ContinuousOn.uncurry_left x₀ hx₀U hA_cont).mono hsub)
  have hK : 0 ≤ M + 1 := (norm_nonneg _).trans ((hM h₀ hc).trans (le_add_of_nonneg_right zero_le_one))
  have hnear : ∀ᶠ x in 𝓝 x₀, ∀ s ∈ Icc α β, ‖A x s‖ < M + 1 :=
    isCompact_Icc.eventually_forall_mem_of_continuousAt (fun x s => ‖A x s‖)
      (Iio (M + 1)) (fun s hs => Iio_mem_nhds ((hM s hs).trans_lt (lt_add_one M)))
      (fun s hs => (hAt s hs).norm)
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, _, hsmall⟩ :=
    exists_pos_gronwallBound_lt (M + 1) (β - α) (ε / 2) (half_pos hε)
  -- Measure the varying equation's defect on the fixed reference solution.
  -- This avoids a separate a priori estimate for all nearby solutions.
  have herr : ∀ᶠ x in 𝓝 x₀, ∀ s ∈ Icc α β, ‖(A x₀ s - A x s) (Z x₀ s)‖ < δ := by
    refine isCompact_Icc.eventually_forall_mem_of_continuousAt
      (fun x s => ‖(A x₀ s - A x s) (Z x₀ s)‖) (Iio δ)
      (x₀ := x₀) (fun s _ => Iio_mem_nhds (by simpa using hδ)) ?_
    intro s hs
    have hbase : ContinuousAt (fun p : F × ℝ => A x₀ p.2) (x₀, s) :=
      (hAt s hs).comp (x := (x₀, s)) (f := fun p : F × ℝ => (x₀, p.2)) (continuousAt_const.prodMk continuousAt_snd)
    exact ((hbase.sub (hAt s hs)).clm_apply
      ((hZ_deriv x₀ hx₀U s (hsub hs)).continuousAt.comp continuousAt_snd)).norm
  have hinit := (hZ₀_cont.continuousAt (hU.mem_nhds hx₀U)).eventually
    (Metric.ball_mem_nhds _ hδ)
  have htime := (hZ_deriv x₀ hx₀U t₀ ht₀).continuousAt.eventually
    (Metric.ball_mem_nhds _ (half_pos hε))
  rw [nhds_prod_eq]
  filter_upwards [((hU.eventually_mem hx₀U).and (hnear.and (herr.and hinit))).prod_mk
    ((eventually_mem_set.mpr ht).and htime)] with ⟨x, t⟩ hp
  rcases hp with ⟨⟨hx, hAx, he, hi⟩, ht', htime'⟩
  have hi' : ‖Z x h₀ - Z x₀ h₀‖ ≤ δ := by
    rw [hZ_initial, hZ_initial, ← dist_eq_norm]
    exact (Metric.mem_ball.mp hi).le
  have hd := linearODE_gronwall (A₁ := A x) (A₂ := A x₀) hc ht'
    (fun s hs => hZ_deriv x hx s (hsub hs))
    (fun s hs => hZ_deriv x₀ hx₀U s (hsub hs)) hi'
    (fun s hs => (hAx s hs).le) (fun s hs => (he s hs).le)
  have hlen : |t - h₀| ≤ β - α :=
    abs_sub_le_iff.mpr ⟨sub_le_sub ht'.2 hc.1, sub_le_sub hc.2 ht'.1⟩
  have hclose : dist (Z x t) (Z x₀ t) < ε / 2 := by
    rw [dist_eq_norm]
    exact (hd.trans (gronwallBound_mono hδ.le hδ.le hK hlen)).trans_lt hsmall
  exact lt_of_le_of_lt (dist_triangle _ (Z x₀ t) _)
    ((add_lt_add hclose (Metric.mem_ball.mp htime')).trans_eq (add_halves ε))

end JointContinuity

end Flow
end ODE
end Analysis
end DifferentialGeometry

end
