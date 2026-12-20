/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.ODE.Gronwall
public import ReasLib.Topology.Connected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Grönwall estimates from any initial point of an interval -/

public section

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f f' : ℝ → E} {a b c t r K η : ℝ}

private theorem norm_le_gronwallBound_forward (hab : a ≤ b)
    (hd : ∀ s ∈ Icc a b, HasDerivWithinAt f (f' s) (Icc a b) s)
    (hi : ‖f a‖ ≤ r) (hb : ∀ s ∈ Icc a b, ‖f' s‖ ≤ K * ‖f s‖ + η) :
    ‖f b‖ ≤ gronwallBound r K η (b - a) := by
  refine norm_le_gronwallBound_of_norm_deriv_right_le (f' := f')
    (fun s hs => (hd s hs).continuousWithinAt) ?_ hi
    (fun s hs => hb s (Ico_subset_Icc_self hs)) b (right_mem_Icc.mpr hab)
  intro s hs
  exact (hd s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
    (Filter.mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc_left hs.1))

/-- Propagate a norm estimate forward or backward, with the same bound in
terms of the elapsed time. One-sided derivatives suffice at the endpoints. -/
theorem norm_le_gronwallBound_of_hasDerivWithinAt
    (hc : c ∈ Icc a b) (ht : t ∈ Icc a b)
    (hd : ∀ s ∈ Icc a b, HasDerivWithinAt f (f' s) (Icc a b) s)
    (hi : ‖f c‖ ≤ r) (hb : ∀ s ∈ Icc a b, ‖f' s‖ ≤ K * ‖f s‖ + η) :
    ‖f t‖ ≤ gronwallBound r K η |t - c| := by
  rcases le_total c t with h | h
  · have sub := Icc_subset_Icc hc.1 ht.2
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact norm_le_gronwallBound_forward (f' := f') h
      (fun s hs => (hd s (sub hs)).mono sub) hi (fun s hs => hb s (sub hs))
  · have sub (s : ℝ) (hs : s ∈ Icc (-c) (-t)) : -s ∈ Icc a b :=
      ⟨ht.1.trans (by linarith [hs.2]), le_trans (by linarith [hs.1]) hc.2⟩
    have hd' (s : ℝ) (hs : s ∈ Icc (-c) (-t)) :
        HasDerivWithinAt (fun x => f (-x)) (-f' (-s)) (Icc (-c) (-t)) s := by
      simpa only [Function.comp_def, id_eq, neg_one_smul] using
        (hd (-s) (sub s hs)).scomp s (hasDerivAt_id s).neg.hasDerivWithinAt
          (show MapsTo (fun x => -id x) (Icc (-c) (-t)) (Icc a b) from fun {x} => sub x)
    have hh := norm_le_gronwallBound_forward (K := K) (η := η) (neg_le_neg h) hd'
      (by simpa only [neg_neg] using hi : ‖f (- -c)‖ ≤ r)
      (fun s hs => by simpa only [norm_neg] using hb (-s) (sub s hs))
    rwa [neg_neg, neg_sub_neg, ← abs_of_nonneg (sub_nonneg.mpr h), abs_sub_comm c t] at hh

/-- The same estimate when derivatives are given in the ambient space. -/
theorem norm_le_gronwallBound_of_hasDerivAt
    (hc : c ∈ Icc a b) (ht : t ∈ Icc a b)
    (hd : ∀ s ∈ Icc a b, HasDerivAt f (f' s) s)
    (hi : ‖f c‖ ≤ r) (hb : ∀ s ∈ Icc a b, ‖f' s‖ ≤ K * ‖f s‖ + η) :
    ‖f t‖ ≤ gronwallBound r K η |t - c| :=
  norm_le_gronwallBound_of_hasDerivWithinAt hc ht
    (fun s hs => (hd s hs).hasDerivWithinAt) hi hb

open Filter Topology Metric in
/-- Solutions agree on an interval if the difference of their velocities is
locally bounded by the distance between them near every coincidence. The
coefficient may vary from neighborhood to neighborhood. -/
theorem ODE.eqOn_of_local_deriv_bound {g g' : ℝ → E} {U : Set ℝ}
    (hU : OrdConnected U) (hc : c ∈ U)
    (hf : ∀ s ∈ U, HasDerivWithinAt f (f' s) U s)
    (hg : ∀ s ∈ U, HasDerivWithinAt g (g' s) U s)
    (he : f c = g c)
    (hl : ∀ x ∈ U, f x = g x → ∃ M : ℝ,
      ∀ᶠ s in 𝓝[U] x, ‖f' s - g' s‖ ≤ M * ‖f s - g s‖) :
    EqOn f g U := by
  refine IsPreconnected.eqOn_of_eventuallyEq (isPreconnected_iff_ordConnected.mpr hU)
    (fun s hs => (hf s hs).continuousWithinAt)
    (fun s hs => (hg s hs).continuousWithinAt) hc he ?_
  intro x hx heq
  obtain ⟨M, hM⟩ := hl x hx heq
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hM
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hδ), self_mem_nhdsWithin] with y hy hyU
  have hsub := hU.uIcc_subset hx hyU
  have hseg := (convex_ball x δ).ordConnected.uIcc_subset (mem_ball_self hδ) hy
  have hd (s : ℝ) (hs : s ∈ uIcc x y) :
      HasDerivWithinAt (f - g) (f' s - g' s) (uIcc x y) s :=
    ((hf s (hsub hs)).sub (hg s (hsub hs))).mono hsub
  have h := norm_le_gronwallBound_of_hasDerivWithinAt left_mem_uIcc right_mem_uIcc hd
    (r := 0) (K := M) (η := 0) (by simp [heq])
    (fun s hs => by rw [add_zero]; exact hball ⟨hseg hs, hsub hs⟩)
  simpa only [Pi.sub_apply, gronwallBound_ε0_δ0, norm_le_zero_iff, sub_eq_zero] using h

/-- The clock of an autonomous lift is determined on the whole interval
by its value at the initial time, including on either side of that time. -/
theorem Set.OrdConnected.eq_add_sub_of_hasDerivWithinAt_one {U : Set ℝ}
    (hU : OrdConnected U) {φ : ℝ → ℝ} (hc : c ∈ U)
    (hd : ∀ s ∈ U, HasDerivWithinAt φ 1 U s) {s : ℝ} (hs : s ∈ U) :
    φ s = φ c + (s - c) := by
  refine ODE.eqOn_of_local_deriv_bound (f' := fun _ => 1) (g' := fun _ => 1)
    (g := fun t => φ c + (t - c)) hU hc hd ?_ (by simp) ?_ hs
  · exact fun t _ =>
      (((hasDerivAt_id' t).sub_const c).const_add (φ c)).hasDerivWithinAt
  · exact fun _ _ _ => ⟨0, Filter.Eventually.of_forall fun _ => by simp⟩

/-- Uniform form for every pair of times in the interval. -/
theorem norm_le_gronwallBound_of_hasDerivAt_Icc
    (hc : c ∈ Icc a b) (ht : t ∈ Icc a b) (hK : 0 ≤ K) (hη : 0 ≤ η)
    (hd : ∀ s ∈ Icc a b, HasDerivAt f (f' s) s)
    (hi : ‖f c‖ ≤ r) (hb : ∀ s ∈ Icc a b, ‖f' s‖ ≤ K * ‖f s‖ + η) :
    ‖f t‖ ≤ gronwallBound r K η (b - a) :=
  (norm_le_gronwallBound_of_hasDerivAt hc ht hd hi hb).trans
    (gronwallBound_mono ((norm_nonneg _).trans hi) hη hK
      (abs_sub_le_iff.mpr ⟨sub_le_sub ht.2 hc.1, sub_le_sub hc.2 ht.1⟩))

/-- The bound scales linearly with the initial radius and the forcing together. -/
theorem gronwallBound_mul_right (r K η t d : ℝ) :
    gronwallBound (r * d) K (η * d) t = gronwallBound r K η t * d := by
  unfold gronwallBound
  split <;> ring

open Filter Asymptotics
open scoped Topology

/-- Jointly send the initial error and the forcing to zero at a fixed time. -/
theorem gronwallBound_tendsto_zero (K T : ℝ) :
    Tendsto (fun z : ℝ × ℝ => gronwallBound z.1 K z.2 T) (𝓝 (0, 0)) (𝓝 0) := by
  have h : Continuous (fun z : ℝ × ℝ => gronwallBound z.1 K z.2 T) := by
    unfold gronwallBound
    split_ifs <;> fun_prop
  simpa only [gronwallBound_ε0_δ0] using h.tendsto (0, 0)

/-- One positive tolerance suffices for both errors in Grönwall's inequality. -/
theorem exists_pos_gronwallBound_lt (K T ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ gronwallBound δ K δ T < ε := by
  have h : Tendsto (fun d : ℝ => gronwallBound d K d T) (𝓝[>] 0) (𝓝 0) :=
    (gronwallBound_tendsto_zero K T).comp
      ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds
        (tendsto_id.mono_left nhdsWithin_le_nhds))
  exact ((eventually_mem_set.mpr self_mem_nhdsWithin).and
    (((gt_mem_nhds hε : ∀ᶠ d in 𝓝 (0 : ℝ), d < ε).filter_mono nhdsWithin_le_nhds).and
      (h.eventually (gt_mem_nhds hε)))).exists

/-- A perturbation that is higher order at the initial time stays higher order
if the forcing is uniformly higher order. The observation time can precede
the initial time and the error scale may vanish. -/
theorem isLittleO_of_gronwall {ι H : Type*} [NormedAddCommGroup H] {l : Filter ι}
    {R : ι → ℝ → E} {g : ι → H} (hc : c ∈ Icc a b) (ht : t ∈ Icc a b)
    (hi : (fun i => R i c) =o[l] g) (K : ℝ)
    (hd : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ s ∈ Icc a b, ∃ v : E,
      HasDerivWithinAt (R i) v (Icc a b) s ∧ ‖v‖ ≤ K * ‖R i s‖ + ε * ‖g i‖) :
    (fun i => R i t) =o[l] g := by
  rw [isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, _, hsmall⟩ := exists_pos_gronwallBound_lt K |t - c| ε hε
  filter_upwards [isLittleO_iff.mp hi hδ, hd δ hδ] with i hi' h
  choose! v hv hb using h
  have hh := norm_le_gronwallBound_of_hasDerivWithinAt hc ht hv hi' hb
  rw [gronwallBound_mul_right] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right hsmall.le (norm_nonneg _))

end
