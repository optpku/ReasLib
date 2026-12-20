/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Topology.Semicontinuity.Envelope
public import ReasLib.Analysis.Convex.EffectiveDomain
public import ReasLib.Data.EReal.Function
import ReasLib.Topology.Semicontinuity.EReal
import Mathlib.Tactic.Linarith

/-!
# Epigraphs of lower semicontinuous envelopes

The real-height epigraph of the lower semicontinuous envelope is the closure
of the original epigraph. The effective domain of the envelope contains the
original effective domain and lies inside its closure. The module also shows
that epigraph closure is upward closed in the height coordinate and that
membership bounds the neighborhood liminf from above.
-/

public section

open Filter Set

universe u

namespace ERealFunction

variable {X : Type u} [TopologicalSpace X]

-- Proof sketch: the main envelope theorem gives that `lowerSemicontinuousEnvelope f` is lower
-- semicontinuous; then apply the epigraph characterization of lower semicontinuity.
/-- The real-height epigraph of the lower semicontinuous envelope is closed. -/
theorem isClosed_realEpigraph_lowerSemicontinuousEnvelope (f : X → EReal) :
    IsClosed (realEpigraph (lowerSemicontinuousEnvelope f)) := by
  exact (lowerSemicontinuousHull_isGreatest f).1.1.isClosed_real_epigraph

-- Proof sketch: any point with `f x < +∞` also satisfies `lowerSemicontinuousEnvelope f x < +∞`
-- because the envelope is majorized by `f`.
/-- The effective domain of `f` is contained in that of its lower semicontinuous envelope. -/
theorem effective_domain_subset_effective_domain_lowerSemicontinuousEnvelope (f : X → EReal) :
    effective_domain f ⊆ effective_domain (lowerSemicontinuousEnvelope f) := by
  intro x hx
  exact mem_effective_domain.mpr
    (lt_of_le_of_lt ((lowerSemicontinuousHull_isGreatest f).1.2 x) (mem_effective_domain.mp hx))

/-- Restricting a lower semicontinuous function to a closed set and
sending the complement to `+∞` preserves lower semicontinuity. -/
private lemma lowerSemicontinuous_piecewise_top_of_isClosed
    {s : Set X} [DecidablePred (· ∈ s)] {g : X → EReal} (hs : IsClosed s)
    (hg : LowerSemicontinuous g) :
    LowerSemicontinuous (fun x : X ↦ if x ∈ s then g x else ⊤) := by
  -- At points of `s`, lower semicontinuity comes from `g`; away from `s`, the open complement
  -- forces the value to stay equal to `⊤` on a neighborhood.
  rw [lowerSemicontinuous_iff]
  intro x
  rw [lowerSemicontinuousAt_iff]
  by_cases hx : x ∈ s
  · have hgx : LowerSemicontinuousAt g x := (lowerSemicontinuous_iff.mp hg) x
    rw [lowerSemicontinuousAt_iff] at hgx
    intro y hy
    have hyg : y < g x := by
      simpa [hx] using hy
    have hy_top : y < (⊤ : EReal) := hyg.trans_le le_top
    have h_event : ∀ᶠ z in nhds x, y < g z := hgx y hyg
    refine h_event.mp ?_
    filter_upwards with z hz_g
    by_cases hz_mem : z ∈ s
    · simpa [hz_mem] using hz_g
    · simpa [hz_mem] using hy_top
  · intro y hy
    have hy_top : y < (⊤ : EReal) := by
      simpa [hx] using hy
    refine Filter.mem_of_superset (hs.isOpen_compl.mem_nhds hx) ?_
    intro z hz
    have hz' : z ∉ s := by
      simpa using hz
    simpa [hz'] using hy_top

/-- The lower semicontinuous envelope equals `+∞` outside the closure of the effective domain. -/
private lemma lowerSemicontinuousEnvelope_eq_top_of_notMem_closure_effective_domain (f : X → EReal)
    {x : X} (hx : x ∉ closure (effective_domain f)) :
    lowerSemicontinuousEnvelope f x = ⊤ := by
  classical
  let g : X → EReal :=
    fun y ↦ if y ∈ closure (effective_domain f) then lowerSemicontinuousEnvelope f y else ⊤
  have hg_lsc : LowerSemicontinuous g := by
    -- The closed-set truncation of the hull is still lower semicontinuous.
    simpa [g] using
      (lowerSemicontinuous_piecewise_top_of_isClosed isClosed_closure
        (lowerSemicontinuousHull_isGreatest f).1.1)
  have hg_le_f : g ≤ f := by
    -- On the closure we use the hull minorization; outside it, `f` must already equal `⊤`.
    intro y
    by_cases hy : y ∈ closure (effective_domain f)
    · simpa [g, hy] using (lowerSemicontinuousHull_isGreatest f).1.2 y
    · have hy_not_dom : y ∉ effective_domain f := fun hy_dom ↦ hy (subset_closure hy_dom)
      have htop_le : (⊤ : EReal) ≤ f y := (not_mem_effective_domain_iff.mp hy_not_dom).ge
      simpa [g, hy] using htop_le
  have hg_le_hull : g ≤ lowerSemicontinuousEnvelope f :=
    (lowerSemicontinuousHull_isGreatest f).2 ⟨hg_lsc, hg_le_f⟩
  -- Evaluating the comparison at a point outside the closure forces the hull to be `⊤` there.
  have htop_le : (⊤ : EReal) ≤ lowerSemicontinuousEnvelope f x := by
    simpa [g, hx] using hg_le_hull x
  exact le_antisymm le_top htop_le

-- Proof sketch: truncate the hull outside `closure (effective_domain f)` by setting it equal to
-- `+∞`; the resulting function is still lower semicontinuous and majorized by `f`, so maximality
-- of the hull forces the hull to be `+∞` away from `closure (effective_domain f)`.
/-- The effective domain of the lower semicontinuous envelope is contained in the closure of
the effective domain of `f`. -/
theorem dom_lowerSemicontinuousHull_subset_closure_dom (f : X → EReal) :
    effective_domain (lowerSemicontinuousEnvelope f) ⊆ closure (effective_domain f) := by
  intro x hx
  by_contra hx_closure
  have htop : lowerSemicontinuousEnvelope f x = ⊤ :=
    lowerSemicontinuousEnvelope_eq_top_of_notMem_closure_effective_domain f hx_closure
  have hx_not_dom : ¬ x ∈ effective_domain (lowerSemicontinuousEnvelope f) := by
    exact not_mem_effective_domain_iff.mpr htop
  exact hx_not_dom hx

/-- Each real-height epigraph point of the lower semicontinuous hull lies
in the closure of the real-height epigraph of the original function. -/
private lemma mem_closure_realEpigraph_of_mem_realEpigraph_lowerSemicontinuousEnvelope
    (f : X → EReal) {x : X} {ξ : ℝ}
    (hξ : lowerSemicontinuousEnvelope f x ≤ (ξ : EReal)) :
    (x, ξ) ∈ closure (realEpigraph f) := by
  -- Test an arbitrary neighborhood of `(x, ξ)` and find a real-height epigraph point of `f` inside it by
  -- combining a product neighborhood with a strict `liminf` witness below a nearby real height.
  rw [mem_closure_iff_nhds]
  intro t ht
  rcases mem_nhds_prod_iff.mp ht with ⟨V, hV, W, hW, hVW⟩
  obtain ⟨v, hξv, hvW⟩ := exists_Ico_subset_of_mem_nhds hW ⟨ξ + 1, by linarith⟩
  let u : ℝ := (ξ + v) / 2
  have hξu : ξ < u := by
    dsimp [u]
    linarith
  have huv : u < v := by
    dsimp [u]
    linarith
  have huW : u ∈ W := by
    apply hvW
    exact ⟨le_of_lt hξu, huv⟩
  have hHull_lt : lowerSemicontinuousEnvelope f x < (u : EReal) := by
    exact lt_of_le_of_lt hξ (by exact_mod_cast hξu)
  have hliminf_lt : liminfAt f x < (u : EReal) := by
    simpa [lowerSemicontinuousHull_eq_liminfAt f x] using hHull_lt
  have hbounded : (nhds x).IsCoboundedUnder (· ≥ ·) f := by
    isBoundedDefault
  have hfreq : ∃ᶠ y in nhds x, f y < (u : EReal) := by
    exact (Filter.frequently_lt_of_liminf_lt hbounded hliminf_lt :
      ∃ᶠ y in nhds x, f y < (u : EReal))
  have hfreqV : ∃ᶠ y in nhds x, f y < (u : EReal) ∧ y ∈ V := by
    exact hfreq.and_eventually hV
  obtain ⟨y, hy_lt, hyV⟩ := hfreqV.exists
  refine ⟨(y, u), ?_⟩
  constructor
  · exact hVW ⟨hyV, huW⟩
  · -- The chosen point lies below the nearby height `u`, hence it belongs to `realEpigraph f`.
    exact mem_realEpigraph.mpr hy_lt.le

-- Proof sketch: one inclusion follows because `epi f ⊆ epi (lowerSemicontinuousHull f)` and the
-- hull epigraph is closed; for the reverse inclusion, use the pointwise `liminf` formula to hit
-- every neighborhood of a point of `epi (lowerSemicontinuousHull f)` with a point of `epi f`.
/-- The real-height epigraph of the lower semicontinuous hull is the closure of the real-height epigraph of `f`. -/
theorem epi_lowerSemicontinuousHull_eq_closure_epi (f : X → EReal) :
    realEpigraph (lowerSemicontinuousEnvelope f) = closure (realEpigraph f) := by
  ext p
  constructor
  · rcases p with ⟨x, ξ⟩
    intro hp
    -- The hard inclusion is exactly the closure helper for points of the hull epigraph.
    exact mem_closure_realEpigraph_of_mem_realEpigraph_lowerSemicontinuousEnvelope f
      (mem_realEpigraph.mp hp)
  · intro hp
    -- The easy inclusion comes from `realEpigraph f ⊆ realEpigraph (lowerSemicontinuousHull f)` and
    -- closedness.
    exact closure_minimal
      (realEpigraph_subset_realEpigraph_iff.mpr (lowerSemicontinuousHull_isGreatest f).1.2)
      (isClosed_realEpigraph_lowerSemicontinuousEnvelope f) hp

end ERealFunction

section

open scoped Topology

variable {X : Type*} [TopologicalSpace X]

/-- The closure of a real-height epigraph is upward closed in its height coordinate. -/
theorem closure_realEpigraph_upward {f : X → EReal} {x : X} {μ ν : ℝ} (hμν : μ ≤ ν) :
    (x, μ) ∈ closure (realEpigraph f) → (x, ν) ∈ closure (realEpigraph f) := by
  rw [← ERealFunction.epi_lowerSemicontinuousHull_eq_closure_epi]
  intro hx
  exact mem_realEpigraph.mpr ((mem_realEpigraph.mp hx).trans (EReal.coe_le_coe_iff.mpr hμν))

/-- A real height in the closure of an epigraph bounds the neighborhood liminf from above. -/
theorem liminf_le_of_mem_closure_realEpigraph {f : X → EReal} {x : X} {μ : ℝ}
    (h : (x, μ) ∈ closure (realEpigraph f)) :
    Filter.liminf f (𝓝 x) ≤ (μ : EReal) := by
  rw [← ERealFunction.epi_lowerSemicontinuousHull_eq_closure_epi] at h
  have hle := mem_realEpigraph.mp h
  rw [ERealFunction.lowerSemicontinuousHull_eq_liminfAt f x] at hle
  exact hle

end
