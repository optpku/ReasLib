/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Oracle.Deferred.Window
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.MetricSpace.ProperSpace.Real
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-!
# Envelopes of affine cuts which have a surviving zero
-/

@[expose] public section

noncomputable section

namespace ValueAdversary.Deferred

open Set

lemma Fits.restrict {w u : Envelope} {l : Line} (h : Fits w l)
    (hs : u.flat = w.flat) (ha : ∀ l : Line, Fits w l → ∀ x, l.atPoint x ≤ u.cap x) :
    Fits u l :=
  ⟨h.slope, hs.symm ▸ h.root, ha l h⟩

lemma Last.restrict {w u : Envelope} (h : Last w)
    (hs : u.flat = w.flat) (ha : ∀ l : Line, Fits w l → ∀ x, l.atPoint x ≤ u.cap x) :
    Last u := by
  intro x
  obtain ⟨v,hv⟩ := h x
  refine ⟨v, fun y => ?_⟩
  obtain ⟨l,r,hl,hr,hr'⟩ := hv y
  exact ⟨l,r,hl.restrict hs ha,hr.restrict hs ha,hr'⟩

/-- A maximum exists even when the upper bound itself has no supporting
affine function with a zero in the allowed interval. -/
lemma attained (w : Envelope) (hc : IsCompact w.flat) (hz : w.flat.Nonempty)
    (hn : ∀ x, 0 ≤ w.cap x) (x : ℝ) :
    ∃ l : Line, Fits w l ∧ 0 ≤ l.atPoint x ∧
      ∀ q : Line, Fits w q → q.atPoint x ≤ l.atPoint x := by
  obtain ⟨z,hz⟩ := hz
  let S := (Icc (-1:ℝ) 1 ×ˢ w.flat) ∩
    ⋂ t : ℝ, {q : ℝ × ℝ | q.1 * (t-q.2) ≤ w.cap t}
  have hS : IsCompact S :=
    (isCompact_Icc.prod hc).inter_right (isClosed_iInter fun t =>
      isClosed_le (continuous_fst.mul (continuous_const.sub continuous_snd)) continuous_const)
  have h0 : ((0:ℝ),z) ∈ S :=
    ⟨⟨by norm_num, hz⟩, mem_iInter.mpr fun t => by simp [hn t]⟩
  obtain ⟨⟨m,b⟩,⟨⟨hm,hb⟩,hu⟩,hmax⟩ := hS.exists_isMaxOn ⟨_,h0⟩
    (f := fun q : ℝ × ℝ => q.1 * (x-q.2))
    ((continuous_fst.mul (continuous_const.sub continuous_snd)).continuousOn)
  refine ⟨⟨m,b⟩, ⟨abs_le.mpr hm, hb, fun t => mem_iInter.mp hu t⟩, ?_, ?_⟩
  · simpa [Line.atPoint] using (show (0:ℝ)*(x-z) ≤ m*(x-b) from hmax h0)
  intro l h
  have hmem : (l.m, l.z) ∈ S :=
    ⟨⟨abs_le.mp h.slope, h.root⟩, mem_iInter.mpr fun t => h.under t⟩
  exact hmax hmem

/-- Remove unusable lines before taking a maximum across coordinates.
This leaves every possible final two-line certificate intact. -/
theorem terminal_window (w : Envelope) (hc : IsCompact w.flat) (hz : w.flat.Nonempty)
    (hn : ∀ x, 0 ≤ w.cap x) (he : Last w) :
    ∃ u : Envelope, u.flat = w.flat ∧ (∀ t, u.cap t ≤ w.cap t) ∧ Play 1 u := by
  choose l hl hn' hm using attained w hc hz hn
  let u : Envelope := ⟨w.flat, fun t => (l t).atPoint t⟩
  have ha : ∀ q : Line, Fits w q → ∀ t, q.atPoint t ≤ u.cap t :=
    fun q h t => hm t q h
  refine ⟨u, rfl, fun t => (hl t).under t,
    hz, hn', fun _ => he.restrict rfl ha, fun x => ?_⟩
  refine ⟨l x, ⟨{(l x).z}, fun _ => 0⟩, (hl x).restrict rfl ha, rfl,
    singleton_subset_iff.mpr (hl x).root, ?_, hn', ⟨_, rfl⟩, fun _ => rfl⟩
  intro t ht
  change t = (l x).z at ht
  simp [ht, Line.atPoint]

end ValueAdversary.Deferred
