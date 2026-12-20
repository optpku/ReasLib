/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Piecewise
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# Removing a point from a connected open set

Local connectedness after puncturing suffices. In a real coordinate chart
of dimension greater than one the image of a punctured ball supplies the
required neighbourhood. The chart may be defined only near the removed
point, so the argument applies to manifolds as well as vector spaces.
-/

public section

open Filter Set
open scoped Topology

variable {X : Type*} [TopologicalSpace X] [T1Space X] {S : Set X}

/-- A locally constant map on the punctured region extends over the missing
point by its value on a connected punctured neighbourhood. -/
theorem IsOpen.isPreconnected_sdiff_singleton_of_punctured_nhds
    (ho : IsOpen S) (hs : IsPreconnected S) (p : X) {U : Set X}
    (hU : U ∈ 𝓝 p) (hu : U ⊆ S) (hc : IsConnected (U \ {p})) :
    IsPreconnected (S \ {p}) := by
  classical
  apply isPreconnected_of_forall_constant
  intro f hf x hx y hy
  obtain ⟨q, hq⟩ := hc.nonempty
  let g := Function.update f p (f q)
  have hfg (z : X) (hz : z ≠ p) : g z = f z := Function.update_of_ne hz _ _
  have hg : ContinuousOn g S := by
    intro z hz
    apply ContinuousAt.continuousWithinAt
    by_cases hzp : z = p
    · subst z
      apply (show ContinuousAt (fun _ : X ↦ f q) p from continuousAt_const).congr
      filter_upwards [hU] with w hw
      by_cases he : w = p
      · simp [g, he]
      rw [hfg w he]
      exact hc.isPreconnected.constant (hf.mono (sdiff_subset_sdiff_left hu)) hq ⟨hw, he⟩
    apply (continuousAt_update_of_ne hzp).mpr
    exact (hf z ⟨hz, hzp⟩).continuousAt
      ((ho.sdiff isClosed_singleton).mem_nhds ⟨hz, hzp⟩)
  have hxy := hs.constant hg hx.1 hy.1
  rwa [hfg x hx.2, hfg y hy.2] at hxy

theorem Metric.isPathConnected_ball_sdiff_singleton
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : 1 < Module.rank ℝ E) (x : E) {r : ℝ} (hr : 0 < r) :
    IsPathConnected (Metric.ball x r \ {x}) := by
  let e : OpenPartialHomeomorph E E := OpenPartialHomeomorph.univBall x r
  have heinj : Function.Injective e := by
    intro y z hyz
    exact e.injOn (by simp [e]) (by simp [e]) hyz
  have herange : Set.range e = Metric.ball x r := by
    simpa only [e, OpenPartialHomeomorph.univBall_source,
      OpenPartialHomeomorph.univBall_target x hr, Set.image_univ] using
      e.image_source_eq_target
  have heimage : e '' ({0}ᶜ : Set E) = Metric.ball x r \ {x} := by
    rw [Set.image_compl_eq_range_sdiff_image heinj, herange, Set.image_singleton]
    simp only [e, OpenPartialHomeomorph.univBall_apply_zero]
  rw [← heimage]
  exact (isPathConnected_compl_singleton_of_one_lt_rank h 0).image
    (OpenPartialHomeomorph.continuous_univBall x r)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A single Euclidean chart at the puncture suffices. -/
theorem IsOpen.isPathConnected_sdiff_singleton_of_chart [LocallyPathConnectedSpace X]
    (ho : IsOpen S) (hs : IsPreconnected S) {p : X} (hp : p ∈ S)
    (hdim : 1 < Module.rank ℝ E) (e : OpenPartialHomeomorph X E) (he : p ∈ e.source) :
    IsPathConnected (S \ {p}) := by
  have ht : e p ∈ e.target := e.map_source he
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem
    (e.open_target.mem_nhds ht) ((e.continuousAt_symm ht).preimage_mem_nhds
      (ho.mem_nhds (by rw [e.left_inv he]; exact hp))))
  have hb : Metric.ball (e p) r ⊆ e.target := fun x hx ↦ (hball hx).1
  let U := e.symm '' Metric.ball (e p) r
  have hU : U ∈ 𝓝 p := (e.isOpen_image_symm_of_subset_target Metric.isOpen_ball hb).mem_nhds
    ⟨e p, Metric.mem_ball_self hr, e.left_inv he⟩
  have hu : U ⊆ S := image_subset_iff.mpr fun x hx ↦ (hball hx).2
  have hi : U \ {p} = e.symm '' (Metric.ball (e p) r \ {e p}) := by
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      exact ⟨x, ⟨hx, fun h ↦ hy ((congrArg e.symm (mem_singleton_iff.mp h)).trans
        (e.left_inv he))⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hne⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, fun h ↦ hne ((e.right_inv (hb hx)).symm.trans
        (congrArg e (mem_singleton_iff.mp h)))⟩
  have hc : IsConnected (U \ {p}) := by
    rw [hi]
    exact ((Metric.isPathConnected_ball_sdiff_singleton hdim (e p) hr).image'
      (e.continuousOn_symm.mono fun _ hx ↦ hb hx.1)).isConnected
  apply (ho.sdiff isClosed_singleton).isConnected_iff_isPathConnected.mp
  exact ⟨hc.nonempty.mono (sdiff_subset_sdiff_left hu),
    ho.isPreconnected_sdiff_singleton_of_punctured_nhds hs p hU hu hc⟩

/-- Puncturing an open connected region in dimension at least two. -/
theorem IsOpen.isPathConnected_sdiff_singleton {V : Set E} (ho : IsOpen V)
    (hs : IsPreconnected V) {p : E} (hp : p ∈ V) (hdim : 1 < Module.rank ℝ E) :
    IsPathConnected (V \ {p}) :=
  ho.isPathConnected_sdiff_singleton_of_chart hs hp hdim
    (OpenPartialHomeomorph.refl E) (mem_univ p)
