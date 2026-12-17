/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Convex.ClosedLinearTilt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith

/-! # Closedness and divergence at the boundary of a convex barrier -/

public section

open Filter Topology
open scoped WithTopConvexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D : Set E} {f : E → ℝ}

/-- Extend a continuous convex objective by infinity. Divergence at excluded
boundary points makes the epigraph closed. -/
theorem ConvexOn.closed_extension_of_boundary_growth (hc : ConvexOn ℝ D f)
    (hf : ContinuousOn f D)
    (h : ∀ x : ℕ → D, ∀ z ∈ frontier D, Tendsto (fun n => (x n : E)) atTop (𝓝 z) →
      Tendsto (fun n => f (x n)) atTop atTop) :
    ClosedConvexFunction (fenchelPrimalExtension D f) := by
  refine closedConvexFunction_fenchelPrimalExtension_iff.mpr ⟨?_, hc⟩
  apply IsSeqClosed.isClosed
  intro u z hu ht
  have hx (n : ℕ) : (u n).1 ∈ D := (hu n).1
  have hy (n : ℕ) : f (u n).1 ≤ (u n).2 := WithTop.coe_le_coe.mp (hu n).2
  have hz : z.1 ∈ D := by
    by_contra he
    have hm : z.1 ∈ frontier D :=
      ⟨mem_closure_of_tendsto ht.fst_nhds (Eventually.of_forall hx), fun hp => he (interior_subset hp)⟩
    have hb : Tendsto (fun n => f (u n).1) atTop atTop :=
      h (fun n => ⟨(u n).1, hx n⟩) z.1 hm ht.fst_nhds
    obtain ⟨n, hn, hn'⟩ :=
      ((hb.eventually (eventually_gt_atTop (z.2 + 1))).and
        (ht.snd_nhds.eventually (gt_mem_nhds (show z.2 < z.2 + 1 by linarith)))).exists
    exact (hy n).not_gt (hn'.trans hn)
  have hu' : Tendsto (fun n => (u n).1) atTop (𝓝[D] z.1) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht.fst_nhds, Eventually.of_forall hx⟩
  exact ⟨hz, WithTop.coe_le_coe.mpr
    (le_of_tendsto_of_tendsto ((hf z.1 hz).tendsto.comp hu') ht.snd_nhds (Eventually.of_forall hy))⟩

/-- Conversely, a closed extension on an open set blows up at every frontier
point. The source filter is arbitrary. -/
theorem ClosedConvexFunction.tendsto_atTop_of_frontier
    (hc : ClosedConvexFunction (fenchelPrimalExtension D f)) (ho : IsOpen D)
    {ι : Type*} {l : Filter ι} {x : ι → E} {z : E}
    (hx : ∀ᶠ i in l, x i ∈ D) (ht : Tendsto x l (𝓝 z)) (hz : z ∈ frontier D) :
    Tendsto (fun i => f (x i)) l atTop := by
  refine tendsto_atTop.2 fun a => ?_
  have hnot : z ∉ {y | y ∈ D ∧ f y ≤ a} := fun h => hz.2 (ho.interior_eq.symm ▸ h.1)
  have hh := ht.eventually ((hc.isClosed_sublevel_extension a).isOpen_compl.mem_nhds hnot)
  filter_upwards [hx, hh] with i hi he
  exact le_of_not_gt fun hl => he ⟨hi, hl.le⟩

/-- A sum of negative logarithms on a strict feasibility region is closed
after extension by infinity. At the boundary the product of all slacks
tends to zero from above. -/
theorem ConvexOn.closed_extension_of_log_slacks (hc : ConvexOn ℝ D f)
    (hf : ContinuousOn f D)
    {ι : Type*} [Fintype ι] (g : ι → E → ℝ) (hg : ∀ i, Continuous (g i))
    (hD : ∀ y, y ∈ D ↔ ∀ i, 0 < g i y)
    (he : ∀ y ∈ D, f y = -∑ i, Real.log (g i y)) :
    ClosedConvexFunction (fenchelPrimalExtension D f) := by
  refine hc.closed_extension_of_boundary_growth hf ?_
  intro x z hz ht
  have ho : IsOpen D := by
    rw [show D = ⋂ i, {y | 0 < g i y} by ext y; simp [hD]]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (hg i)
  have hx (j : ℕ) (i : ι) : 0 < g i (x j) := (hD _).mp (x j).2 i
  have hno : ¬ ∀ i, 0 < g i z := fun h => hz.2 (ho.interior_eq.symm ▸ (hD z).mpr h)
  obtain ⟨i, hi⟩ := not_forall.mp hno
  have h0 : g i z = 0 :=
    le_antisymm (le_of_not_gt hi) (ge_of_tendsto' ((hg i).continuousAt.tendsto.comp ht)
      fun j => (hx j i).le)
  have hprod : Continuous (fun y => ∏ i, g i y) :=
    continuous_finsetProd _ fun i _ => hg i
  have hz' : ∏ i, g i z = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0
  have hu : Tendsto (fun j => ∏ i, g i (x j)) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall fun j => Finset.prod_pos fun l _ => hx j l⟩
    simpa only [hz', Function.comp_def] using (hprod.tendsto z).comp ht
  have hlog := tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hu)
  apply hlog.congr
  intro j
  change -Real.log (∏ i, g i (x j)) = f (x j)
  rw [Real.log_prod (fun i _ => (hx j i).ne'), he _ (x j).2]
