/-
Released under Apache 2.0 license as described in the file LICENSE.
Mathematical reference: Sun and Yuan, Optimization Theory and Methods, §12.2.
-/

module

public import ReasLib.Optimization.LineSearch.ApproximateMinimum
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Tactic.Linarith

/-!
# Vanishing directions for approximate line minimization

A linear estimate with a negative quadratic term bounds the directions
near a cluster point. If the estimate also controls the one-sided merit
derivative at joint limits, every such direction tends to zero.
-/

public section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace ApproximateLineSearch

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {P V : E → ℝ} {G : E → E} {x d : ℕ → E} {e : ℕ → ℝ}
  {δ μ : ℝ} {a : E} {φ : ℕ → ℕ}

/-- The model estimate itself bounds the direction, even when the
constraint violation need not vanish. -/
theorem direction_bound {g v : E} {c : ℝ} (hm : 0 < μ)
    (hh : ⟪g,v⟫ - c ≤ -(μ * ‖v‖^2)) :
    ‖v‖ ≤ 1 + (‖g‖ + |c|) / μ := by
  have hp := norm_nonneg g
  have hc := abs_nonneg c
  rw [← sub_le_iff_le_add', le_div_iff₀ hm]
  rcases le_total ‖v‖ 1 with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hm.le).trans (add_nonneg hp hc)
  have hu : -(‖g‖*‖v‖) ≤ ⟪g,v⟫ := (abs_le.mp (abs_real_inner_le_norm g v)).1
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le h)
  linarith only [hu, hh, le_abs_self c, mul_le_mul_of_nonneg_left h hc,
    mul_nonneg hm.le (norm_nonneg v)]

/-- Along any convergent subsequence of iterates the corresponding
directions tend to zero. The last hypothesis is needed only at joint
limits of this run. In particular no uniform remainder for the line
derivative on a neighborhood of the limit is required. -/
theorem tendsto_direction_zero [ProperSpace E]
    (hp : Continuous P) (he : Summable e) (hδ : 0 < δ)
    (hstep : ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) δ,
      P (x (k+1)) ≤ P (x k + t • d k) + e k)
    (hG : ContinuousAt G a) (hV : ContinuousAt V a) (hm : 0 < μ)
    (hquad : ∀ k, ⟪G (x k),d k⟫ - V (x k) ≤ -(μ * ‖d k‖^2))
    (hφ : Tendsto φ atTop atTop) (hx : Tendsto (x ∘ φ) atTop (𝓝 a))
    (hslope : ∀ (v : E) (j : ℕ → ℕ), Tendsto j atTop atTop →
      Tendsto ((d ∘ φ) ∘ j) atTop (𝓝 v) →
      ∃ s, HasDerivWithinAt (fun t : ℝ => P (a + t • v)) s (Ici 0) 0 ∧
        s ≤ ⟪G a,v⟫ - V a) :
    Tendsto (d ∘ φ) atTop (𝓝 0) := by
  have hg := hG.tendsto.comp hx
  have hv := hV.tendsto.comp hx
  let C := 1 + (‖G a‖ + |V a|) / μ
  have hb : ∀ᶠ i in atTop, (d ∘ φ) i ∈ Metric.closedBall (0:E) (C + 1) := by
    have ht := ((hg.norm.add hv.abs).div_const μ).const_add 1
    filter_upwards [ht.eventually (gt_mem_nhds (lt_add_one C))] with i hi
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (direction_bound hm (hquad (φ i))).trans (le_of_lt hi)
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra h
  rw [not_eventually] at h
  have hbad : ∃ᶠ i in atTop, (d ∘ φ) i ∈
      Metric.closedBall (0:E) (C+1) ∩ {v | ε ≤ dist v 0} :=
    ((show ∃ᶠ i in atTop, ¬dist ((d ∘ φ) i) 0 < ε from h).and_eventually hb).mono
      (fun _ ⟨hh,hb'⟩ => ⟨hb',le_of_not_gt hh⟩)
  obtain ⟨v, hmem, j, hj, hd⟩ := tendsto_subseq_of_frequently_bounded
    (Metric.isBounded_closedBall.subset inter_subset_left) hbad
  have hdist : ε ≤ dist v 0 :=
    closure_minimal inter_subset_right (isClosed_le continuous_const (continuous_id.dist
      continuous_const)) hmem
  have hn : 0 < ‖v‖ := by rw [dist_zero_right] at hdist; exact hε.trans_le hdist
  have hmin := isMinOn_of_cluster (x := x) (d := d) hp he hδ.le hstep
    (hφ.comp hj.tendsto_atTop) (hx.comp hj.tendsto_atTop) hd
  obtain ⟨s, hs, hs'⟩ := hslope v j hj.tendsto_atTop hd
  have hlim : ⟪G a,v⟫ - V a ≤ -(μ*‖v‖^2) :=
    le_of_tendsto_of_tendsto'
      (((hg.comp hj.tendsto_atTop).inner (𝕜 := ℝ) hd).sub (hv.comp hj.tendsto_atTop))
      ((hd.norm.pow 2).const_mul μ).neg (fun i => hquad (φ (j i)))
  exact (neg_neg_of_pos (mul_pos hm (pow_pos hn 2))).not_ge
    ((nonneg_right_deriv hδ hmin hs).trans (hs'.trans hlim))

end ApproximateLineSearch
