/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Topology.Instances.EReal.Lemmas
public import ReasLib.Data.EReal.Function
public import ReasLib.Analysis.Convex.EffectiveDomain
public import ReasLib.Analysis.Order.LiminfAt
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import ReasLib.Analysis.Convex.Function
import ReasLib.Analysis.InnerProductSpace.Chebyshev
import ReasLib.Topology.Semicontinuity.EReal
public import Mathlib.Analysis.InnerProductSpace.Basic
public import ReasLib.Analysis.Convex.GammaZero
public import ReasLib.Topology.Semicontinuity.EnvelopeEpigraph
import ReasLib.Analysis.Convex.Segment
import Mathlib.Tactic.Positivity

/-!
# Lower semicontinuous convex envelopes

The lower semicontinuous convex envelope is the greatest lower semicontinuous convex minorant
of an extended-real-valued function. On a complete real inner product space, its real-height
epigraph is the closed convex hull of the original epigraph. For a proper convex function
with an open effective domain and continuous values there, the envelope agrees with the
function on that domain and uses the liminf from within the domain on its boundary.

## References

* Heinz H. Bauschke and Patrick L. Combettes,
  *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 9.
-/

@[expose] public section

open Filter Set

universe u

namespace ERealFunction

section TopologicalModule

variable {H : Type u} [TopologicalSpace H] [AddCommGroup H] [Module ℝ H]

/-- The lower semicontinuous minorants of an extended-real-valued function with convex
real-height epigraphs. -/
def lowerSemicontinuousConvexMinorants (f : H → EReal) : Set (H → EReal) :=
  {g | LowerSemicontinuous g ∧ Convex ℝ (realEpigraph g) ∧ g ≤ f}

/-- A function is a lower semicontinuous convex minorant of `f` exactly when it is lower
semicontinuous, has a convex real-height epigraph, and is pointwise dominated by `f`. -/
-- Proof sketch: unfold `lowerSemicontinuousConvexMinorants`; membership in the defining set is
-- exactly the displayed conjunction.
theorem mem_lowerSemicontinuousConvexMinorants_iff (f g : H → EReal) :
    g ∈ lowerSemicontinuousConvexMinorants f ↔
      LowerSemicontinuous g ∧ Convex ℝ (realEpigraph g) ∧ g ≤ f := by
  -- Unfolding the defining set shows that membership is exactly the displayed conjunction.
  rfl

/-- The lower semicontinuous convex envelope of `f` is the supremum, in the
function lattice, of all lower semicontinuous convex minorants of `f`. -/
noncomputable def lowerSemicontinuousConvexEnvelope (f : H → EReal) : H → EReal :=
  sSup (lowerSemicontinuousConvexMinorants f)

/-- The lower semicontinuous convex envelope is computed pointwise as the supremum of the values of
all lower semicontinuous convex minorants of `f` at that point. -/
-- Proof sketch: rewrite the function-lattice supremum pointwise using
-- `sSup_apply_eq_sSup_image`.
theorem lowerSemicontinuousConvexEnvelope_apply (f : H → EReal) (x : H) :
    lowerSemicontinuousConvexEnvelope f x =
      sSup ((fun g : H → EReal ↦ g x) '' lowerSemicontinuousConvexMinorants f) := by
  -- Evaluate the supremum in the function lattice at `x` and rewrite it as a supremum of values.
  change sSup (lowerSemicontinuousConvexMinorants f) x =
    sSup ((fun g : H → EReal ↦ g x) '' lowerSemicontinuousConvexMinorants f)
  exact sSup_apply_eq_sSup_image

/-- The envelope is the indexed supremum of its lower semicontinuous convex minorants. -/
private theorem lowerSemicontinuousConvexEnvelope_eq_iSup_minorants (f : H → EReal) :
    lowerSemicontinuousConvexEnvelope f =
      ⨆ g : lowerSemicontinuousConvexMinorants f, (g : H → EReal) :=
  sSup_eq_iSup' _

/-- The lower semicontinuous convex envelope lies pointwise below the original function. -/
theorem lowerSemicontinuousConvexEnvelope_le (f : H → EReal) :
    lowerSemicontinuousConvexEnvelope f ≤ f := by
  rw [lowerSemicontinuousConvexEnvelope_eq_iSup_minorants]
  exact iSup_le fun g ↦ ((mem_lowerSemicontinuousConvexMinorants_iff f g.1).mp g.2).2.2

/-- The lower semicontinuous convex envelope is lower semicontinuous. -/
theorem lowerSemicontinuous_lowerSemicontinuousConvexEnvelope (f : H → EReal) :
    LowerSemicontinuous (lowerSemicontinuousConvexEnvelope f) := by
  rw [lowerSemicontinuousConvexEnvelope_eq_iSup_minorants]
  have hSup :
      (⨆ g : lowerSemicontinuousConvexMinorants f, (g : H → EReal)) =
        fun x ↦ ⨆ g : lowerSemicontinuousConvexMinorants f, g.1 x :=
    funext fun _ ↦ iSup_apply
  rw [hSup]
  exact lowerSemicontinuous_iSup fun g : lowerSemicontinuousConvexMinorants f ↦
    ((mem_lowerSemicontinuousConvexMinorants_iff f g.1).mp g.2).1

/-- The real-height epigraph of the lower semicontinuous convex envelope is convex. -/
theorem convex_epigraph_lowerSemicontinuousConvexEnvelope (f : H → EReal) :
    Convex ℝ (realEpigraph (lowerSemicontinuousConvexEnvelope f)) := by
  rw [lowerSemicontinuousConvexEnvelope_eq_iSup_minorants]
  exact convex_realEpigraph_iSup (fun g : lowerSemicontinuousConvexMinorants f ↦ g.1)
    (fun g ↦ ((mem_lowerSemicontinuousConvexMinorants_iff f g.1).mp g.2).2.1)

/-- Every lower semicontinuous minorant with convex real-height epigraph lies below the lower
semicontinuous convex envelope. -/
theorem le_lowerSemicontinuousConvexEnvelope {f g : H → EReal}
    (hg_lsc : LowerSemicontinuous g) (hg_conv : Convex ℝ (realEpigraph g)) (hg_le : g ≤ f) :
    g ≤ lowerSemicontinuousConvexEnvelope f := by
  rw [lowerSemicontinuousConvexEnvelope_eq_iSup_minorants]
  exact le_iSup (fun k : lowerSemicontinuousConvexMinorants f ↦ k.1)
    ⟨g, (mem_lowerSemicontinuousConvexMinorants_iff f g).mpr ⟨hg_lsc, hg_conv, hg_le⟩⟩

/-- The lower semicontinuous convex envelope is the greatest lower semicontinuous convex minorant
in the pointwise order. -/
theorem lowerSemicontinuousConvexEnvelope_isGreatest (f : H → EReal) :
    IsGreatest (lowerSemicontinuousConvexMinorants f) (lowerSemicontinuousConvexEnvelope f) := by
  refine ⟨(mem_lowerSemicontinuousConvexMinorants_iff _ _).mpr
    ⟨lowerSemicontinuous_lowerSemicontinuousConvexEnvelope f,
      convex_epigraph_lowerSemicontinuousConvexEnvelope f,
      lowerSemicontinuousConvexEnvelope_le f⟩, ?_⟩
  intro g hg
  obtain ⟨hg_lsc, hg_conv, hg_le⟩ := (mem_lowerSemicontinuousConvexMinorants_iff f g).mp hg
  exact le_lowerSemicontinuousConvexEnvelope hg_lsc hg_conv hg_le

/-- At every point, the lower semicontinuous convex envelope agrees with its own neighborhood
liminf. -/
theorem lowerSemicontinuousConvexEnvelope_eq_liminfAt (f : H → EReal) (x : H) :
    lowerSemicontinuousConvexEnvelope f x = liminfAt (lowerSemicontinuousConvexEnvelope f) x := by
  apply le_antisymm
  · exact (lowerSemicontinuous_lowerSemicontinuousConvexEnvelope f).le_liminf x
  · rw [liminfAt, Filter.liminf_eq_sSup_sInf]
    refine sSup_le fun y hy ↦ ?_
    rcases hy with ⟨V, hV, rfl⟩
    exact sInf_le ⟨x, mem_of_mem_nhds hV, rfl⟩

/-- The real-height epigraph of the lower semicontinuous convex envelope is closed. -/
theorem isClosed_epigraph_lowerSemicontinuousConvexEnvelope (f : H → EReal) :
    IsClosed (realEpigraph (lowerSemicontinuousConvexEnvelope f)) :=
  (lowerSemicontinuous_iff_isClosed_real_epigraph _).mp
    (lowerSemicontinuous_lowerSemicontinuousConvexEnvelope f)

/-- The effective domain of the lower semicontinuous convex envelope contains the convex hull
of the original effective domain. -/
theorem convexHull_dom_subset_dom_lowerSemicontinuousConvexEnvelope (f : H → EReal) :
    convexHull ℝ (effective_domain f) ⊆ effective_domain (lowerSemicontinuousConvexEnvelope f) := by
  refine convexHull_min (fun x hx ↦ ?_) (effective_domain_convex_of_is_convex_function
    (convex_epigraph_lowerSemicontinuousConvexEnvelope f))
  exact mem_effective_domain.mpr
    (lt_of_le_of_lt (lowerSemicontinuousConvexEnvelope_le f x) (mem_effective_domain.mp hx))

omit [TopologicalSpace H] [AddCommGroup H] [Module ℝ H] in
/-- Setting a function to `⊤` outside `C` restricts its real-height epigraph to `C × ℝ`. -/
private theorem realEpigraph_piecewise_top_eq_inter
    (C : Set H) [DecidablePred (· ∈ C)] (g : H → EReal) :
    realEpigraph (fun x ↦ if x ∈ C then g x else ⊤) =
      realEpigraph g ∩ (C ×ˢ Set.univ) := by
  ext ⟨x, ξ⟩
  by_cases hx : x ∈ C <;> simp [mem_realEpigraph, hx, EReal.coe_ne_top]

/-- Outside the closed convex hull of the original effective domain, the lower semicontinuous
convex envelope takes the value `⊤`. -/
private theorem envelope_eq_top_of_notMem_closedConvexHull
    (f : H → EReal) {x : H} (hx : x ∉ closedConvexHull ℝ (effective_domain f)) :
    lowerSemicontinuousConvexEnvelope f x = ⊤ := by
  classical
  let C := closedConvexHull ℝ (effective_domain f)
  let g : H → EReal := fun y ↦ if y ∈ C then lowerSemicontinuousConvexEnvelope f y else ⊤
  have hg_epi : realEpigraph g =
      realEpigraph (lowerSemicontinuousConvexEnvelope f) ∩ (C ×ˢ Set.univ) :=
    realEpigraph_piecewise_top_eq_inter C (lowerSemicontinuousConvexEnvelope f)
  have hg_lsc : LowerSemicontinuous g := by
    apply (lowerSemicontinuous_iff_isClosed_real_epigraph g).mpr
    rw [hg_epi]
    exact (isClosed_epigraph_lowerSemicontinuousConvexEnvelope f).inter
      (isClosed_closedConvexHull.prod isClosed_univ)
  have hg_conv : Convex ℝ (realEpigraph g) := by
    rw [hg_epi]
    exact (convex_epigraph_lowerSemicontinuousConvexEnvelope f).inter
      (convex_closedConvexHull.prod convex_univ)
  have hg_le : g ≤ f := by
    intro y
    by_cases hy : y ∈ C
    · simpa [g, hy] using lowerSemicontinuousConvexEnvelope_le f y
    · have hy_top : f y = ⊤ :=
        not_mem_effective_domain_iff.mp fun hy_dom ↦ hy (subset_closedConvexHull hy_dom)
      rw [hy_top]
      exact le_top
  have hle := le_lowerSemicontinuousConvexEnvelope hg_lsc hg_conv hg_le x
  have htop : (⊤ : EReal) ≤ lowerSemicontinuousConvexEnvelope f x := by
    simpa only [g, ite_eq_right (show x ∉ C from hx)] using hle
  exact le_antisymm le_top htop

/-- The effective domain of the lower semicontinuous convex envelope is contained in the closure
of the convex hull of the original effective domain. -/
theorem dom_lowerSemicontinuousConvexEnvelope_subset_closure_convexHull_dom
    [IsTopologicalAddGroup H] [ContinuousConstSMul ℝ H] (f : H → EReal) :
    effective_domain (lowerSemicontinuousConvexEnvelope f) ⊆
      closure (convexHull ℝ (effective_domain f)) := by
  rw [← closedConvexHull_eq_closure_convexHull]
  intro x hx
  by_contra hx_out
  exact (not_mem_effective_domain_iff.mpr
    (envelope_eq_top_of_notMem_closedConvexHull f hx_out)) hx

/-- A function with convex real-height epigraph has the same lower semicontinuous envelope
and lower semicontinuous convex envelope. -/
theorem lowerSemicontinuousEnvelope_eq_convexEnvelope
    [IsTopologicalAddGroup H] [ContinuousConstSMul ℝ H]
    (f : H → EReal) (hf : Convex ℝ (realEpigraph f)) :
    lowerSemicontinuousEnvelope f = lowerSemicontinuousConvexEnvelope f := by
  have hconv : Convex ℝ (realEpigraph (lowerSemicontinuousEnvelope f)) := by
    rw [epi_lowerSemicontinuousHull_eq_closure_epi]
    exact hf.closure
  obtain ⟨hlsc, hle⟩ := (lowerSemicontinuousHull_isGreatest f).1
  apply le_antisymm
  · exact (lowerSemicontinuousConvexEnvelope_isGreatest f).2
      ((mem_lowerSemicontinuousConvexMinorants_iff _ _).mpr ⟨hlsc, hconv, hle⟩)
  · exact (lowerSemicontinuousHull_isGreatest f).2
      ⟨lowerSemicontinuous_lowerSemicontinuousConvexEnvelope f,
        lowerSemicontinuousConvexEnvelope_le f⟩

end TopologicalModule

/-- On a complete real inner product space, if `f` has convex real-height epigraph and a
nonempty strict negative sublevel set, the strict negative sublevel set of its lower
semicontinuous envelope lies in the closure of that of `f`. -/
theorem strictSublevel_zero_lscEnvelope_subset_closure
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → EReal) (hconv : Convex ℝ (realEpigraph f))
    (hneg : (strictRealSublevelSet f 0).Nonempty) :
    strictRealSublevelSet (lowerSemicontinuousEnvelope f) 0 ⊆
      closure (strictRealSublevelSet f 0) := by
  intro x hx
  rw [mem_strictRealSublevelSet] at hx
  obtain ⟨r, hxr, hr0⟩ := EReal.lt_iff_exists_real_btwn.mp hx
  have hr_neg : r < 0 := by simpa using hr0
  have hxr_closure : (x, r) ∈ closure (realEpigraph f) := by
    rw [← epi_lowerSemicontinuousHull_eq_closure_epi f]
    exact mem_realEpigraph.mpr hxr.le
  rcases mem_closure_iff_seq_limit.mp hxr_closure with ⟨p, hp_mem, hp_tendsto⟩
  have hp_tendsto_fst := hp_tendsto.fst_nhds
  have hp_tendsto_snd := hp_tendsto.snd_nhds
  -- The heights are eventually negative, so their base points lie in the strict sublevel set.
  have hEventually_neg : ∀ᶠ n in atTop, (p n).2 < 0 :=
    hp_tendsto_snd (Iio_mem_nhds hr_neg)
  have hEventually_mem : ∀ᶠ n in atTop, (p n).1 ∈ strictRealSublevelSet f 0 := by
    filter_upwards [hEventually_neg] with n hn
    exact mem_strictRealSublevelSet.mpr
      ((mem_realEpigraph.mp (hp_mem n)).trans_lt (by simpa using hn))
  exact mem_closure_of_tendsto hp_tendsto_fst hEventually_mem

/-- On a complete real inner product space, the lower semicontinuous envelope preserves the
closure of the strict negative sublevel set of a function with convex real-height epigraph
and a nonempty strict negative sublevel set. -/
theorem closure_strictSublevel_zero_eq_lscEnvelope
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → EReal) (hconv : Convex ℝ (realEpigraph f))
    (hneg : (strictRealSublevelSet f 0).Nonempty) :
    closure (strictRealSublevelSet f 0) =
      closure (strictRealSublevelSet (lowerSemicontinuousEnvelope f) 0) := by
  have hsubset :
      strictRealSublevelSet f 0 ⊆ strictRealSublevelSet (lowerSemicontinuousEnvelope f) 0 := by
    intro x hx
    rw [mem_strictRealSublevelSet] at hx ⊢
    exact ((lowerSemicontinuousHull_isGreatest f).1.2 x).trans_lt hx
  exact le_antisymm (closure_mono hsubset)
    (closure_minimal (strictSublevel_zero_lscEnvelope_subset_closure f hconv hneg)
      isClosed_closure)

/-- On a complete real inner product space, the lower semicontinuous convex envelope preserves
the closure of the strict negative sublevel set of a function with convex real-height epigraph
and a nonempty strict negative sublevel set. -/
theorem closure_strictSublevel_zero_eq_lscConvexEnvelope
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → EReal) (hconv : Convex ℝ (realEpigraph f))
    (hneg : (strictRealSublevelSet f 0).Nonempty) :
    closure (strictRealSublevelSet f 0) =
      closure (strictRealSublevelSet (lowerSemicontinuousConvexEnvelope f) 0) := by
  rw [← lowerSemicontinuousEnvelope_eq_convexEnvelope f hconv]
  exact closure_strictSublevel_zero_eq_lscEnvelope f hconv hneg

section BoundaryLiminf

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The boundary-liminf extension of a function valued in `]-∞,+∞]` keeps its values on the
effective domain, takes the neighborhood liminf on the remaining frontier, and is `⊤` outside
the closure of the effective domain. -/
noncomputable def boundaryLiminfExtensionEReal
    (g : H → Set.Ioi (⊥ : EReal)) : H → EReal := by
  classical
  exact fun x ↦
    if x ∈ effectiveDomain g then
      g x
    else if x ∈ frontier (effectiveDomain g) then
      liminfAt (fun y : H ↦ (g y : EReal)) x
    else
      ⊤

/-- On the effective domain, the boundary-liminf extension agrees with `g`. -/
-- Proof sketch: unfold `boundaryLiminfExtensionEReal` and evaluate the first branch of the
-- defining `if`.
theorem boundaryLiminfExtensionEReal_of_mem_effectiveDomain
    (g : H → Set.Ioi (⊥ : EReal)) {x : H} (hx : x ∈ effectiveDomain g) :
    boundaryLiminfExtensionEReal g x = g x := by
  -- The first branch of the piecewise definition is active on the effective domain.
  classical
  simp [boundaryLiminfExtensionEReal, hx]

/-- The boundary-liminf extension is `⊤` outside the closure of the effective domain. -/
private theorem boundaryExtension_eq_top_of_notMem_closure
    (g : H → Set.Ioi (⊥ : EReal)) {x : H} (hx : x ∉ closure (effectiveDomain g)) :
    boundaryLiminfExtensionEReal g x = ⊤ := by
  have hx_not_mem : x ∉ effectiveDomain g := by
    intro hx_mem
    exact hx (subset_closure hx_mem)
  have hx_not_frontier : x ∉ frontier (effectiveDomain g) := by
    intro hx_frontier
    exact hx hx_frontier.1
  -- Both tests in the definition fail, so only the exterior `⊤` branch remains.
  classical
  simp [boundaryLiminfExtensionEReal, hx_not_mem, hx_not_frontier]

/-- The boundary-liminf extension of a frontier point uses the liminf branch whenever the point is
not already in the effective domain. -/
private theorem boundaryExtension_eq_liminf_of_mem_frontier
    (g : H → Set.Ioi (⊥ : EReal)) {x : H}
    (hx_not_mem : x ∉ effectiveDomain g) (hx_frontier : x ∈ frontier (effectiveDomain g)) :
    boundaryLiminfExtensionEReal g x = liminfAt (fun y : H ↦ (g y : EReal)) x := by
  -- The first branch is excluded and the second branch is exactly the frontier case.
  classical
  simp [boundaryLiminfExtensionEReal, hx_not_mem, hx_frontier]

/-- If the real representative of `g` is continuous on its open effective domain, the
extended-real coercion of `g` is lower semicontinuous at each point of that domain. -/
private theorem lowerSemicontinuousAt_coe_of_mem_open_domain
    (g : H → Set.Ioi (⊥ : EReal))
    (hopen : IsOpen (effectiveDomain g))
    (hcont : ContinuousOn (fun x : H ↦ (g x : EReal).toReal) (effectiveDomain g))
    {x : H} (hx : x ∈ effectiveDomain g) :
    LowerSemicontinuousAt (fun y : H ↦ (g y : EReal)) x := by
  let G : H → EReal := fun y ↦ (((g y : EReal).toReal : ℝ) : EReal)
  have hGcont : ContinuousOn G (effectiveDomain g) := by
    -- Compose the real-valued continuity hypothesis with the continuous coercion `ℝ → EReal`.
    simpa [G] using (continuous_coe_real_ereal.comp_continuousOn' hcont)
  have hGcontAt : ContinuousAt G x :=
    (hGcont x hx).continuousAt (hopen.mem_nhds hx)
  have hEq :
      G =ᶠ[nhds x] (fun y : H ↦ (g y : EReal)) := by
    -- On a neighborhood inside the open effective domain, `toReal` followed by coercion recovers
    -- the original `EReal` value.
    filter_upwards [hopen.mem_nhds hx] with y hy
    have hy_top : (g y : EReal) ≠ ⊤ :=
      ne_of_lt (mem_effectiveDomain_iff.mp hy)
    have hy_bot : (g y : EReal) ≠ ⊥ :=
      ne_of_gt (show (⊥ : EReal) < (g y : EReal) from (g y).2)
    simpa [G] using (EReal.coe_toReal hy_top hy_bot)
  -- Continuous functions are lower semicontinuous, and eventual equality transfers continuity.
  exact (hGcontAt.congr hEq).lowerSemicontinuousAt

/-- The boundary-liminf extension is the lower semicontinuous envelope when the effective
domain is open and the real representative is continuous there. -/
private theorem boundaryExtension_eq_lowerSemicontinuousEnvelope
    (g : H → Set.Ioi (⊥ : EReal))
    (hopen : IsOpen (effectiveDomain g))
    (hcont : ContinuousOn (fun x : H ↦ (g x : EReal).toReal) (effectiveDomain g)) :
    boundaryLiminfExtensionEReal g =
      lowerSemicontinuousEnvelope (fun x : H ↦ (g x : EReal)) := by
  let F : H → EReal := fun x ↦ (g x : EReal)
  funext x
  by_cases hx : x ∈ effectiveDomain g
  · -- On the interior, the hull agrees with `g` because `g` is already lower semicontinuous there.
    have hlsc :
        LowerSemicontinuousAt (fun y : H ↦ (g y : EReal)) x :=
      lowerSemicontinuousAt_coe_of_mem_open_domain g hopen hcont hx
    have hhull : lowerSemicontinuousEnvelope F x = F x :=
      (lowerSemicontinuousAt_iff_lowerSemicontinuousHull_eq F x).mp hlsc
    calc
      boundaryLiminfExtensionEReal g x = F x := by
        simpa [F] using boundaryLiminfExtensionEReal_of_mem_effectiveDomain g hx
      _ = lowerSemicontinuousEnvelope F x := hhull.symm
  · by_cases hx_frontier : x ∈ frontier (effectiveDomain g)
    · -- On the boundary, both the explicit extension and the hull are the same liminf.
      calc
        boundaryLiminfExtensionEReal g x = liminfAt F x := by
          simpa [F] using
            boundaryExtension_eq_liminf_of_mem_frontier g hx hx_frontier
        _ = lowerSemicontinuousEnvelope F x := by
          symm
          exact lowerSemicontinuousHull_eq_liminfAt F x
    · -- Away from the closure, both functions are forced onto the `+∞` branch.
      have hx_not_closure : x ∉ closure (effectiveDomain g) := by
        intro hx_closure
        have hx_not_interior : x ∉ interior (effectiveDomain g) := by
          intro hx_int
          exact hx (interior_subset hx_int)
        exact hx_frontier ⟨hx_closure, hx_not_interior⟩
      have hx_not_dom_hull : x ∉ effective_domain (lowerSemicontinuousEnvelope F) := by
        intro hx_dom_hull
        exact hx_not_closure <| by
          simpa [F, effectiveDomain, effective_domain] using
            (dom_lowerSemicontinuousHull_subset_closure_dom F hx_dom_hull)
      have hhull_top : lowerSemicontinuousEnvelope F x = ⊤ :=
        not_mem_effective_domain_iff.mp hx_not_dom_hull
      calc
        boundaryLiminfExtensionEReal g x = ⊤ :=
          boundaryExtension_eq_top_of_notMem_closure g hx_not_closure
        _ = lowerSemicontinuousEnvelope F x := hhull_top.symm

/-- The boundary-liminf extension of a proper convex function with open effective domain and
continuous real representative there equals the lower semicontinuous convex envelope. -/
theorem boundaryLiminfExtensionEReal_eq_lowerSemicontinuousConvexEnvelope
    (g : H → Set.Ioi (⊥ : EReal))
    (hconv : IsConvexOn g (effectiveDomain g))
    (hopen : IsOpen (effectiveDomain g))
    (hcont : ContinuousOn (fun x : H ↦ (g x : EReal).toReal) (effectiveDomain g)) :
    boundaryLiminfExtensionEReal g =
      lowerSemicontinuousConvexEnvelope (fun x : H ↦ (g x : EReal)) := by
  exact (boundaryExtension_eq_lowerSemicontinuousEnvelope g hopen hcont).trans
    (lowerSemicontinuousEnvelope_eq_convexEnvelope _ hconv.convex_realEpigraph)

/-- If a lower semicontinuous function with convex real-height epigraph takes the value
`⊥` at one point, its value at each point is either `⊥` or `⊤`. -/
private theorem eq_bot_or_top_of_lsc_of_convex_realEpigraph
    {f : H → EReal} (hf_lsc : LowerSemicontinuous f) (hf_conv : Convex ℝ (realEpigraph f))
    {x : H} (hx : f x = ⊥) (y : H) :
    f y = ⊥ ∨ f y = ⊤ := by
  by_cases hy_dom : y ∈ effective_domain f
  · have hx_dom : x ∈ effective_domain f := by
      rw [mem_effective_domain, hx]
      exact bot_lt_top
    let u : ℕ → H := fun n ↦
      (1 / (n + 2 : ℝ)) • x + (1 - 1 / (n + 2 : ℝ)) • y
    have hu : Tendsto u atTop (nhds y) :=
      tendsto_reciprocal_convex_combination_to_right x y
    have hu_bot : ∀ n : ℕ, f (u n) = ⊥ := by
      intro n
      have hα_pos : 0 < 1 / (n + 2 : ℝ) := by
        exact one_div_pos.mpr (by positivity : (0 : ℝ) < n + 2)
      have hα_lt_one : 1 / (n + 2 : ℝ) < 1 := by
        have h : 1 / (n + 2 : ℝ) < 1 / (1 : ℝ) := by
          refine (one_div_lt_one_div (α := ℝ) ?_ ?_).2 ?_
          · positivity
          · norm_num
          · exact_mod_cast Nat.succ_lt_succ (Nat.succ_pos n)
        simpa using h
      have hαE : 0 < ((1 / (n + 2 : ℝ) : ℝ) : EReal) :=
        EReal.coe_pos.mpr hα_pos
      have hineq :=
        (convex_epigraph_iff_jensen_on_dom f).mp hf_conv hx_dom hy_dom hα_pos hα_lt_one
      rw [hx, EReal.mul_bot_of_pos hαE, EReal.bot_add] at hineq
      exact le_bot_iff.mp hineq
    have hseq :
        ∀ ⦃z : H⦄ ⦃v : ℕ → H⦄, Tendsto v atTop (nhds z) → f z ≤ liminf (f ∘ v) atTop :=
      (lowerSemicontinuous_iff_seq_le_liminf f).mp hf_lsc
    have hliminf : f y ≤ liminf (f ∘ u) atTop :=
      hseq hu
    have hconst : (f ∘ u) = fun _ : ℕ ↦ (⊥ : EReal) := by
      -- The strict convex combinations stay at `-∞`, so the sequence is constantly `⊥`.
      funext n
      exact hu_bot n
    rw [hconst, Filter.liminf_const] at hliminf
    exact Or.inl (le_bot_iff.mp hliminf)
  · exact Or.inr (not_mem_effective_domain_iff.mp hy_dom)

/-- For a function that is Jensen convex on its open effective domain and whose real representative
is continuous there, the boundary-liminf extension is everywhere strictly above `⊥`. -/
-- Proof sketch: first identify `boundaryLiminfExtensionEReal g` with the lower semicontinuous
-- convex envelope of `g`; then use lower semicontinuity plus convex epigraph to rule out a single
-- `-∞` value, because the interior witness supplied by the nonempty effective domain has a finite
-- value.
theorem boundaryLiminfExtensionEReal_ne_bot
    (g : H → Set.Ioi (⊥ : EReal))
    (hconv : IsConvexOn g (effectiveDomain g))
    (hopen : IsOpen (effectiveDomain g))
    (hcont : ContinuousOn (fun x : H ↦ (g x : EReal).toReal) (effectiveDomain g))
    (x : H) :
    ⊥ < boundaryLiminfExtensionEReal g x := by
  let F : H → EReal := fun y ↦ (g y : EReal)
  have hmain :
      boundaryLiminfExtensionEReal g =
        lowerSemicontinuousConvexEnvelope F :=
    boundaryLiminfExtensionEReal_eq_lowerSemicontinuousConvexEnvelope g hconv hopen hcont
  have henv_lsc : LowerSemicontinuous (lowerSemicontinuousConvexEnvelope F) :=
    lowerSemicontinuous_lowerSemicontinuousConvexEnvelope F
  have henv_conv : Convex ℝ (realEpigraph (lowerSemicontinuousConvexEnvelope F)) :=
    convex_epigraph_lowerSemicontinuousConvexEnvelope F
  rcases hconv.nonempty with ⟨x₀, hx₀⟩
  have hx₀_val :
      lowerSemicontinuousConvexEnvelope F x₀ = g x₀ := by
    -- The interior branch of the boundary extension gives a concrete finite witness.
    calc
      lowerSemicontinuousConvexEnvelope F x₀ = boundaryLiminfExtensionEReal g x₀ := by
        exact (congrFun hmain x₀).symm
      _ = g x₀ := boundaryLiminfExtensionEReal_of_mem_effectiveDomain g hx₀
  have hnot_bot : boundaryLiminfExtensionEReal g x ≠ ⊥ := by
    intro hx_bot
    have henv_bot : lowerSemicontinuousConvexEnvelope F x = ⊥ := by
      rw [← congrFun hmain x]
      exact hx_bot
    have hx₀_split :
        lowerSemicontinuousConvexEnvelope F x₀ = ⊥ ∨
          lowerSemicontinuousConvexEnvelope F x₀ = ⊤ :=
      eq_bot_or_top_of_lsc_of_convex_realEpigraph
        henv_lsc henv_conv henv_bot x₀
    rcases hx₀_split with hx₀_bot | hx₀_top
    · have hx₀_ne_bot : (g x₀ : EReal) ≠ ⊥ :=
        ne_of_gt (show (⊥ : EReal) < (g x₀ : EReal) from (g x₀).2)
      exact hx₀_ne_bot (hx₀_val.symm.trans hx₀_bot)
    · have hx₀_ne_top : (g x₀ : EReal) ≠ ⊤ :=
        ne_of_lt (mem_effectiveDomain_iff.mp hx₀)
      exact hx₀_ne_top (hx₀_val.symm.trans hx₀_top)
  -- Once equality with `⊥` is impossible, the value is automatically strictly above `⊥`.
  exact lt_of_le_of_ne bot_le (Ne.symm hnot_bot)

/-- The boundary-liminf extension valued in `]-∞,+∞]` for a function that is Jensen convex on its
open effective domain and whose real representative is continuous there. -/
noncomputable def boundaryLiminfExtension
    (g : H → Set.Ioi (⊥ : EReal))
    (hconv : IsConvexOn g (effectiveDomain g))
    (hopen : IsOpen (effectiveDomain g))
    (hcont : ContinuousOn (fun x : H ↦ (g x : EReal).toReal) (effectiveDomain g)) :
    H → Set.Ioi (⊥ : EReal) :=
  fun x ↦
    ⟨boundaryLiminfExtensionEReal g x,
      boundaryLiminfExtensionEReal_ne_bot g hconv hopen hcont x⟩

/-- Coercing the subtype-valued boundary-liminf extension to `EReal` recovers the explicit
piecewise formula. -/
-- Proof sketch: unfold `boundaryLiminfExtension`.
theorem boundaryLiminfExtension_coe
    (g : H → Set.Ioi (⊥ : EReal))
    (hconv : IsConvexOn g (effectiveDomain g))
    (hopen : IsOpen (effectiveDomain g))
    (hcont : ContinuousOn (fun x : H ↦ (g x : EReal).toReal) (effectiveDomain g))
    (x : H) :
    (boundaryLiminfExtension g hconv hopen hcont x : EReal) =
      boundaryLiminfExtensionEReal g x := by
  -- Coercing out of the subtype simply forgets the proof component.
  rfl

/-- For a function that is Jensen convex on its open effective domain and whose real representative
is continuous there, the subtype-valued boundary-liminf extension belongs to `Γ₀(H)`. -/
-- Proof sketch: rewrite the coercion of the subtype-valued extension as the lower semicontinuous
-- convex envelope, use its lower semicontinuity and epigraph convexity, and then
-- restrict the envelope Jensen inequality to the effective domain of the subtype-valued function.
theorem boundaryLiminfExtension_mem_gammaZero
    (g : H → Set.Ioi (⊥ : EReal))
    (hconv : IsConvexOn g (effectiveDomain g))
    (hopen : IsOpen (effectiveDomain g))
    (hcont : ContinuousOn (fun x : H ↦ (g x : EReal).toReal) (effectiveDomain g)) :
    boundaryLiminfExtension g hconv hopen hcont ∈ Γ₀(H) := by
  rw [mem_gammaZero_iff]
  let F : H → EReal := fun x ↦ (g x : EReal)
  have hmain :
      boundaryLiminfExtensionEReal g =
        lowerSemicontinuousConvexEnvelope F :=
    boundaryLiminfExtensionEReal_eq_lowerSemicontinuousConvexEnvelope
      g hconv hopen hcont
  have hcoe_eq :
      (fun x : H ↦ (boundaryLiminfExtension g hconv hopen hcont x : EReal)) =
        lowerSemicontinuousConvexEnvelope F := by
    -- The subtype-valued extension is just the `EReal` extension equipped with the non-`⊥` proof.
    funext x
    calc
      (boundaryLiminfExtension g hconv hopen hcont x : EReal) =
          boundaryLiminfExtensionEReal g x :=
        boundaryLiminfExtension_coe g hconv hopen hcont x
      _ = lowerSemicontinuousConvexEnvelope F x :=
        congrFun hmain x
  constructor
  · simpa [hcoe_eq] using
      (lowerSemicontinuous_lowerSemicontinuousConvexEnvelope F)
  · refine ⟨?_, subset_rfl, ?_⟩
    · rcases hconv.nonempty with ⟨x₀, hx₀⟩
      refine ⟨x₀, ?_⟩
      have hx₀_val :
          (boundaryLiminfExtension g hconv hopen hcont x₀ : EReal) = g x₀ := by
        calc
          (boundaryLiminfExtension g hconv hopen hcont x₀ : EReal) =
              boundaryLiminfExtensionEReal g x₀ :=
            boundaryLiminfExtension_coe g hconv hopen hcont x₀
          _ = g x₀ :=
            boundaryLiminfExtensionEReal_of_mem_effectiveDomain g hx₀
      simpa [effectiveDomain, hx₀_val] using (mem_effectiveDomain_iff.mp hx₀)
    · intro x hx y hy α hα hα_lt_one
      have hx_dom : x ∈ effective_domain (lowerSemicontinuousConvexEnvelope F) := by
        rw [mem_effective_domain]
        rw [← congrFun hcoe_eq x]
        exact mem_effectiveDomain_iff.mp hx
      have hy_dom : y ∈ effective_domain (lowerSemicontinuousConvexEnvelope F) := by
        rw [mem_effective_domain]
        rw [← congrFun hcoe_eq y]
        exact mem_effectiveDomain_iff.mp hy
      have hcoef : (1 - (α : EReal)) = ((1 - α : ℝ) : EReal) := by
        rw [EReal.coe_sub]
        norm_num
      -- Apply the convex-envelope Jensen inequality on its effective domain.
      have hineq_env :
          lowerSemicontinuousConvexEnvelope F (α • x + (1 - α) • y) ≤
            (α : EReal) * lowerSemicontinuousConvexEnvelope F x +
              (1 - α : EReal) * lowerSemicontinuousConvexEnvelope F y := by
        rw [hcoef]
        exact (convex_epigraph_iff_jensen_on_dom (lowerSemicontinuousConvexEnvelope F)).1
          (convex_epigraph_lowerSemicontinuousConvexEnvelope F) hx_dom hy_dom hα hα_lt_one
      calc
        (boundaryLiminfExtension g hconv hopen hcont (α • x + (1 - α) • y) : EReal) =
            lowerSemicontinuousConvexEnvelope F (α • x + (1 - α) • y) :=
          congrFun hcoe_eq (α • x + (1 - α) • y)
        _ ≤ (α : EReal) * lowerSemicontinuousConvexEnvelope F x +
              (1 - α : EReal) * lowerSemicontinuousConvexEnvelope F y :=
          hineq_env
        _ = (α : EReal) * (boundaryLiminfExtension g hconv hopen hcont x : EReal) +
              (1 - α : EReal) * (boundaryLiminfExtension g hconv hopen hcont y : EReal) := by
          rw [(congrFun hcoe_eq x).symm, (congrFun hcoe_eq y).symm]

end BoundaryLiminf

end ERealFunction

namespace ERealFunction

open Set
open scoped InnerProductSpace

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- A point in the convex hull of the effective domain of `f` lifts to a point in the convex
hull of its real-height epigraph. -/
private theorem exists_mem_convexHull_epigraph_of_mem_convexHull_dom
    (f : H → EReal) {y : H} (hy : y ∈ convexHull ℝ (effective_domain f)) :
    ∃ η : ℝ, (y, η) ∈ convexHull ℝ (realEpigraph f) := by
  rw [← fst_image_realEpigraph f] at hy
  change y ∈ convexHull ℝ ((LinearMap.fst ℝ H ℝ) '' realEpigraph f) at hy
  rw [← LinearMap.image_convexHull] at hy
  rcases hy with ⟨⟨z, η⟩, hzη, hz⟩
  change z = y at hz
  exact ⟨η, hz ▸ hzη⟩

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- At an effective-domain point where `f` is different from `⊥`, its value converted by
`toReal` gives a point of the real-height epigraph. -/
private theorem mem_epigraph_toReal_of_mem_dom_of_ne_bot_local
    (f : H → EReal) {x : H} (hx : x ∈ effective_domain f) (hbot : f x ≠ ⊥) :
    (x, (f x).toReal) ∈ realEpigraph f := by
  -- Excluding both infinities lets `toReal` recover the original `EReal` value.
  have htop : f x ≠ ⊤ := ne_of_lt ((mem_effective_domain).mp hx)
  simp [mem_realEpigraph, EReal.coe_toReal htop hbot]

omit [CompleteSpace H] in
/-- The closed convex hull of `realEpigraph f` is stable under nonnegative
vertical translation. -/
private theorem vertical_translate_mem_closure_convexHull_epigraph
    (f : H → EReal) {y : H} {η t : ℝ}
    (hyη : (y, η) ∈ closure (convexHull ℝ (realEpigraph f))) (ht : 0 ≤ t) :
    (y, η + t) ∈ closure (convexHull ℝ (realEpigraph f)) := by
  let v : H × ℝ := (0, t)
  have himage_mem :
      v + (y, η) ∈ closure ((fun p : H × ℝ ↦ v + p) '' convexHull ℝ (realEpigraph f)) := by
    -- Translate the closure point by continuity of addition.
    simpa [v, add_comm, add_left_comm, add_assoc] using
      mem_closure_image
        (f := fun p : H × ℝ ↦ v + p)
        ((continuous_const.add continuous_id).continuousAt) hyη
  have htranslate_epi :
      (fun p : H × ℝ ↦ v + p) '' realEpigraph f ⊆ realEpigraph f := by
    intro q hq
    rcases hq with ⟨p, hp, rfl⟩
    rcases p with ⟨x, ξ⟩
    -- Real-height epigraphs are upward closed in the second coordinate.
    rw [mem_realEpigraph] at hp ⊢
    simpa [v, add_comm, add_left_comm, add_assoc] using
      le_trans hp
        (show (ξ : EReal) ≤ ((ξ + t : ℝ) : EReal) by
          exact_mod_cast (le_add_of_nonneg_right ht))
  have htranslate_hull :
      (fun p : H × ℝ ↦ v + p) '' convexHull ℝ (realEpigraph f) ⊆
        convexHull ℝ (realEpigraph f) := by
    -- Transport the convex hull through the affine translation map and then use monotonicity.
    rw [show
        (fun p : H × ℝ ↦ v + p) '' convexHull ℝ (realEpigraph f) =
          ((AffineEquiv.constVAdd ℝ (H × ℝ) v).toAffineMap) '' convexHull ℝ (realEpigraph f) by
            ext p
            simp [vadd_eq_add]]
    rw [AffineMap.image_convexHull ((AffineEquiv.constVAdd ℝ (H × ℝ) v).toAffineMap) (realEpigraph f)]
    exact convexHull_mono htranslate_epi
  -- The translated closure still lies in the original closed convex hull.
  exact
    (closure_mono htranslate_hull) <| by
      simpa [v, add_comm, add_left_comm, add_assoc] using himage_mem

omit [CompleteSpace H] in
/-- A positive height gap and the projection variational inequality on the closed convex hull
of the real-height epigraph imply that `f` never takes the value `⊥`. -/
private theorem strict_gap_excludes_bot_values
    (f : H → EReal) {x p : H} {ξ π : ℝ}
    (hξπ : ξ < π)
    (hvari :
      ∀ {y : H} {η : ℝ}, (y, η) ∈ closure (convexHull ℝ (realEpigraph f)) →
        ⟪y - p, x - p⟫_ℝ + (η - π) * (ξ - π) ≤ 0) :
    ∀ y : H, f y ≠ ⊥ := by
  intro y hybot
  let A : ℝ := ⟪y - p, x - p⟫_ℝ
  let η : ℝ := π - (|A| + 1) / (π - ξ)
  have hgap_pos : 0 < π - ξ := sub_pos.mpr hξπ
  have hη_mem : (y, η) ∈ closure (convexHull ℝ (realEpigraph f)) := by
    have hη_epi : (y, η) ∈ realEpigraph f := by
      -- If `f y = ⊥`, then every real height lies in the epigraph above `y`.
      rw [mem_realEpigraph]
      simp [hybot]
    exact subset_closure (subset_convexHull ℝ (realEpigraph f) hη_epi)
  have hineq :
      A + (η - π) * (ξ - π) ≤ 0 := by
    simpa [A, η] using hvari hη_mem
  have hcalc : (η - π) * (ξ - π) = |A| + 1 := by
    -- The chosen ordinate makes the vertical contribution exactly `|A| + 1`.
    dsimp [η]
    have hgap_ne : π - ξ ≠ 0 := ne_of_gt hgap_pos
    field_simp [hgap_ne]
    ring
  have hA_nonneg : 0 ≤ A + |A| := by
    nlinarith [neg_abs_le A]
  have hA_pos : 0 < A + (|A| + 1) := by
    nlinarith
  rw [hcalc] at hineq
  linarith

omit [CompleteSpace H] in
/-- The closed convex hull of `realEpigraph f` is contained in the epigraph
of the lower semicontinuous convex envelope. -/
private theorem closure_convexHull_epigraph_subset_envelopeEpigraph
    (f : H → EReal) :
    closure (convexHull ℝ (realEpigraph f)) ⊆ realEpigraph (lowerSemicontinuousConvexEnvelope f) := by
  -- The envelope epigraph is closed and convex, and it already contains every point of
  -- `realEpigraph f`.
  refine closure_minimal ?_ (isClosed_epigraph_lowerSemicontinuousConvexEnvelope f)
  exact convexHull_min
    (realEpigraph_subset_realEpigraph_iff.mpr (lowerSemicontinuousConvexEnvelope_le f))
    (convex_epigraph_lowerSemicontinuousConvexEnvelope f)

-- Proof sketch: first show that `closure (convexHull ℝ (realEpigraph f))` lies in the epigraph of the
-- lower semicontinuous convex envelope because the latter epigraph is already closed and convex.
-- For the reverse inclusion, set up the projection of an assumed exterior point onto the closed
-- convex hull and reduce the remaining work to vertical translation and affine
-- minorant arguments.
set_option maxHeartbeats 800000 in
/-- On a complete real inner product space, the real-height epigraph of the lower semicontinuous
convex envelope of `f` is the closure of the convex hull of the real-height epigraph of `f`. -/
theorem envelopeEpigraph_eq_closure_convexHull
    (f : H → EReal) :
    realEpigraph (lowerSemicontinuousConvexEnvelope f) =
      closure (convexHull ℝ (realEpigraph f)) := by
  apply le_antisymm
  · intro q hq
    rcases q with ⟨x, ξ⟩
    let C : Set (H × ℝ) := closure (convexHull ℝ (realEpigraph f))
    by_cases hqC : (x, ξ) ∈ C
    · -- If the point is already in the closed convex hull, there is nothing left to prove.
      simpa [C] using hqC
    have hx_dom : x ∈ effective_domain (lowerSemicontinuousConvexEnvelope f) := by
      -- A real epigraph ordinate forces the envelope value at `x` to be finite.
      rw [mem_effective_domain]
      exact lt_of_le_of_lt (mem_realEpigraph |>.mp hq) (EReal.coe_lt_top ξ)
    have hx_closure_dom : x ∈ closure (convexHull ℝ (effective_domain f)) :=
      dom_lowerSemicontinuousConvexEnvelope_subset_closure_convexHull_dom f hx_dom
    have hconvexHull_dom_nonempty : (convexHull ℝ (effective_domain f)).Nonempty := by
      by_contra h_empty
      rw [Set.not_nonempty_iff_eq_empty.mp h_empty, closure_empty] at hx_closure_dom
      exact hx_closure_dom
    rcases hconvexHull_dom_nonempty with ⟨y, hy⟩
    rcases exists_mem_convexHull_epigraph_of_mem_convexHull_dom (f := f) (y := y) hy with
        ⟨η, hyη⟩
    have hC_nonempty : C.Nonempty := by
      refine ⟨(y, η), ?_⟩
      simpa [C] using subset_closure hyη
    obtain ⟨proj, hproj_mem, hvari⟩ :
        ∃ proj : H × ℝ, proj ∈ C ∧
          ∀ {y : H} {η : ℝ}, (y, η) ∈ C →
            ⟪y - proj.1, x - proj.1⟫_ℝ + (η - proj.2) * (ξ - proj.2) ≤ 0 := by
      -- Transport the closed convex set to the Hilbert product for metric projection.
      let C₂ : Set (WithLp 2 (H × ℝ)) := WithLp.ofLp ⁻¹' C
      have hC₂_nonempty : C₂.Nonempty := by
        obtain ⟨z, hz⟩ := hC_nonempty
        exact ⟨WithLp.toLp 2 z, hz⟩
      have hC₂_closed : IsClosed C₂ :=
        (isClosed_closure (s := convexHull ℝ (realEpigraph f))).preimage
          (WithLp.homeomorphProd 2 H ℝ).continuous
      have hC₂_convex : Convex ℝ C₂ :=
        (convex_convexHull ℝ (realEpigraph f)).closure.linear_preimage
          (WithLp.linearEquiv 2 ℝ (H × ℝ)).toLinearMap
      let hChebyshev := isChebyshev_of_nonempty_isClosed_convex
        hC₂_nonempty hC₂_closed hC₂_convex
      let q₂ : WithLp 2 (H × ℝ) := WithLp.toLp 2 (x, ξ)
      let proj₂ := projectionPoint C₂ hChebyshev q₂
      let proj : H × ℝ := WithLp.ofLp proj₂
      have hproj_char : proj₂ ∈ C₂ ∧ ∀ z ∈ C₂, ⟪z - proj₂, q₂ - proj₂⟫_ℝ ≤ 0 :=
        (eq_projectionPoint_iff_mem_and_inner_sub_right_nonpos hChebyshev hC₂_convex).mp rfl
      refine ⟨proj, hproj_char.1, ?_⟩
      intro y η hyη
      -- The product inner product separates the base-space and height contributions.
      have h := hproj_char.2 (WithLp.toLp 2 (y, η)) hyη
      simpa only [WithLp.prod_inner_apply, WithLp.ofLp_sub, WithLp.ofLp_toLp,
        q₂, proj, Prod.fst_sub, Prod.snd_sub, Real.inner_apply] using h
    have hξ_le_proj : ξ ≤ proj.2 := by
      -- Vertical translation of the projection point gives a one-step test forcing `ξ ≤ π`.
      have hproj_up : (proj.1, proj.2 + 1) ∈ C := by
        exact
          vertical_translate_mem_closure_convexHull_epigraph
            (f := f) hproj_mem (by norm_num)
      have hineq : (proj.2 + 1 - proj.2) * (ξ - proj.2) ≤ 0 := by
        simpa using hvari hproj_up
      linarith
    by_cases hξ_eq_proj : ξ = proj.2
    · -- In the equal-height case, the closed half-space contains the convex hull of the domain.
      have hconvHull_dom_nonpos :
          convexHull ℝ (effective_domain f) ⊆ {y : H | ⟪y - proj.1, x - proj.1⟫_ℝ ≤ 0} := by
        intro y hy
        -- Lift each convex-hull domain point to a convex-hull epigraph point and apply `hvari`.
        rcases exists_mem_convexHull_epigraph_of_mem_convexHull_dom (f := f) (y := y) hy with
            ⟨η, hη⟩
        have hηC : (y, η) ∈ C := by
          simpa [C] using subset_closure hη
        have hineq :=
          hvari hηC
        rw [hξ_eq_proj, sub_self, mul_zero, add_zero] at hineq
        exact hineq
      have hclosed_nonpos :
          IsClosed {y : H | ⟪y - proj.1, x - proj.1⟫_ℝ ≤ 0} := by
        -- The half-space is closed because the underlying inner-product functional is continuous.
        exact
          isClosed_le
            ((continuous_id.sub continuous_const).inner continuous_const)
            continuous_const
      have hx_nonpos : ⟪x - proj.1, x - proj.1⟫_ℝ ≤ 0 := by
        -- Closedness extends the half-space membership from `convexHull effective_domain f` to its closure.
        exact
          (closure_minimal hconvHull_dom_nonpos hclosed_nonpos) hx_closure_dom
      have hinner_eq_zero : ⟪x - proj.1, x - proj.1⟫_ℝ = 0 :=
        le_antisymm hx_nonpos real_inner_self_nonneg
      have hx_proj : x = proj.1 := by
        -- Vanishing self-inner-product collapses the base-space residual.
        have hsub : x - proj.1 = 0 := by
          simpa using inner_self_eq_zero.mp hinner_eq_zero
        exact sub_eq_zero.mp hsub
      have hq_mem : (x, ξ) ∈ C := by
        -- The projection point itself lies in `C`, so equality of both coordinates is impossible.
        simpa [hx_proj, hξ_eq_proj] using hproj_mem
      exact False.elim (hqC hq_mem)
    · have hξ_lt_proj : ξ < proj.2 := lt_of_le_of_ne hξ_le_proj hξ_eq_proj
      have hno_bot :
          ∀ y : H, f y ≠ ⊥ :=
        strict_gap_excludes_bot_values
          (f := f) (x := x) (p := proj.1) (ξ := ξ) (π := proj.2) hξ_lt_proj hvari
      let u : H := (proj.2 - ξ)⁻¹ • (x - proj.1)
      let g : H → EReal := fun y ↦ ((⟪y - proj.1, u⟫_ℝ + proj.2 : ℝ) : EReal)
      have hg_le_f : g ≤ f := by
        intro y
        by_cases hy : y ∈ effective_domain f
        · have hfy_top : f y ≠ ⊤ := ne_of_lt ((mem_effective_domain).mp hy)
          have hfy_bot : f y ≠ ⊥ := hno_bot y
          have hyC : (y, (f y).toReal) ∈ C := by
            -- The finite `toReal` height belongs to the original epigraph, hence to `C`.
            have hy_epi :
                (y, (f y).toReal) ∈ realEpigraph f :=
              mem_epigraph_toReal_of_mem_dom_of_ne_bot_local
                (f := f) hy hfy_bot
            simpa [C] using subset_closure (subset_convexHull ℝ (realEpigraph f) hy_epi)
          have hineq :
              ⟪y - proj.1, x - proj.1⟫_ℝ +
                  ((f y).toReal - proj.2) * (ξ - proj.2) ≤ 0 := by
            simpa using hvari hyC
          have hgap_pos : 0 < proj.2 - ξ := sub_pos.mpr hξ_lt_proj
          have hinner_le :
              ⟪y - proj.1, x - proj.1⟫_ℝ ≤
                ((f y).toReal - proj.2) * (proj.2 - ξ) := by
            -- Rewrite the variational inequality with the positive gap `π - ξ`.
            nlinarith
          have hscaled :
              ⟪y - proj.1, u⟫_ℝ ≤ (f y).toReal - proj.2 := by
            -- Divide by the positive gap to isolate the affine slope.
            have hdiv :
                ⟪y - proj.1, x - proj.1⟫_ℝ / (proj.2 - ξ) ≤
                  (f y).toReal - proj.2 := by
              refine (div_le_iff₀ hgap_pos).2 ?_
              exact hinner_le
            dsimp only [u]
            rw [real_inner_smul_right, mul_comm, ← div_eq_mul_inv]
            exact hdiv
          have hreal :
              ⟪y - proj.1, u⟫_ℝ + proj.2 ≤ (f y).toReal := by
            linarith
          have hcast :
              ((⟪y - proj.1, u⟫_ℝ + proj.2 : ℝ) : EReal) ≤
                (((f y).toReal : ℝ) : EReal) := by
            exact_mod_cast hreal
          simpa [g, EReal.coe_toReal hfy_top hfy_bot] using hcast
        · have hy_not_lt_top : ¬ f y < ⊤ := by
            simpa [mem_effective_domain] using hy
          have hfy_top : f y = ⊤ := by
            exact le_antisymm le_top (le_of_not_gt hy_not_lt_top)
          rw [hfy_top]
          exact le_top
      have hg_lsc : LowerSemicontinuous g := by
        have hg_cont : Continuous g := by
          -- The affine real formula is continuous, and coercion `ℝ → EReal` preserves continuity.
          have hreal : Continuous (fun y : H ↦ ⟪y - proj.1, u⟫_ℝ + proj.2) :=
            (((continuous_id.sub continuous_const).inner continuous_const).add continuous_const)
          exact continuous_coe_real_ereal.comp hreal
        exact hg_cont.lowerSemicontinuous
      have hg_conv : Convex ℝ (realEpigraph g) := by
        let A : H × ℝ →ᵃ[ℝ] ℝ :=
          AffineMap.mk'
            (fun q : H × ℝ ↦ q.2 - (⟪q.1 - proj.1, u⟫_ℝ + proj.2))
            ((LinearMap.snd ℝ H ℝ) -
              ((InnerProductSpace.toDual ℝ H u) : H →ₗ[ℝ] ℝ).comp
                (LinearMap.fst ℝ H ℝ))
            (proj.1, proj.2)
            (fun q ↦ by
              rcases q with ⟨y, η⟩
              simp [sub_eq_add_neg, add_comm, add_assoc,
                InnerProductSpace.toDual_apply_apply, real_inner_comm])
        have hpre : realEpigraph g = A ⁻¹' Set.Ici (0 : ℝ) := by
          ext q
          rcases q with ⟨y, η⟩
          constructor
          · intro hq
            rw [Set.mem_preimage, Set.mem_Ici]
            have hq' :
                ((⟪y - proj.1, u⟫_ℝ + proj.2 : ℝ) : EReal) ≤ (η : EReal) := by
              simpa [g] using hq
            have hreal : ⟪y - proj.1, u⟫_ℝ + proj.2 ≤ η := by
              exact_mod_cast hq'
            simpa [A, g] using sub_nonneg.mpr hreal
          · intro hq
            rw [Set.mem_preimage, Set.mem_Ici] at hq
            have hreal : ⟪y - proj.1, u⟫_ℝ + proj.2 ≤ η := by
              simpa [A, g] using sub_nonneg.mp hq
            have hcast :
                ((⟪y - proj.1, u⟫_ℝ + proj.2 : ℝ) : EReal) ≤ (η : EReal) := by
              exact_mod_cast hreal
            simpa [g] using hcast
        rw [hpre]
        exact (convex_Ici (0 : ℝ)).affine_preimage A
      have hg_le_env :
          g ≤ lowerSemicontinuousConvexEnvelope f :=
        le_lowerSemicontinuousConvexEnvelope
          hg_lsc hg_conv hg_le_f
      have hq_env :
          lowerSemicontinuousConvexEnvelope f x ≤ ξ :=
        (mem_realEpigraph).mp hq
      have hπ_le_gx :
          (proj.2 : EReal) ≤ g x := by
        have hgap_nonneg : 0 ≤ (proj.2 - ξ)⁻¹ := by
          exact inv_nonneg.mpr (sub_nonneg.mpr hξ_le_proj)
        have hinner_nonneg :
            0 ≤ ⟪x - proj.1, u⟫_ℝ := by
          -- At `x`, the affine support value is at least the intercept `π`.
          simpa only [u, real_inner_smul_right] using
            mul_nonneg hgap_nonneg (real_inner_self_nonneg (x := x - proj.1))
        have hreal : proj.2 ≤ ⟪x - proj.1, u⟫_ℝ + proj.2 := by
          linarith
        have hcast :
            ((proj.2 : ℝ) : EReal) ≤
              ((⟪x - proj.1, u⟫_ℝ + proj.2 : ℝ) : EReal) := by
          exact_mod_cast hreal
        simpa [g] using hcast
      have hπ_le_ξ : (proj.2 : EReal) ≤ (ξ : EReal) := by
        exact le_trans hπ_le_gx (le_trans (hg_le_env x) hq_env)
      have hπ_le_ξ_real : proj.2 ≤ ξ := by
        exact_mod_cast hπ_le_ξ
      exact False.elim ((not_le_of_gt hξ_lt_proj) hπ_le_ξ_real)
  · -- The easy inclusion is the closed-convex minimality argument.
    exact closure_convexHull_epigraph_subset_envelopeEpigraph f

end ERealFunction
