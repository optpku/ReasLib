/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Limits of continuous lifts

A continuous lift over a filter with a preconnected basis eventually lies
in one sheet over any evenly covered neighborhood of the limit.
-/

public section

open Filter Set
open scoped Topology

/-- Continuous lifts have limits above an evenly covered point with nonempty
fiber. The nonempty fiber also accounts for the case of the bottom filter. -/
theorem IsEvenlyCovered.exists_tendsto_lift {ι X E Y I : Type*}
    [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace Y] [TopologicalSpace I]
    {π : E → Y} {y : Y} {l : Filter X} {s : ι → Set X} {p : ι → Prop} {f : X → E}
    (h : IsEvenlyCovered π y I) (hy : y ∈ range π)
    (B : l.HasBasis p s) (hpc : ∀ i, p i → IsPreconnected (s i))
    (hf : ∀ i, p i → ContinuousOn f (s i)) (hl : Tendsto (π ∘ f) l (𝓝 y)) :
    ∃ z, π z = y ∧ Tendsto f l (𝓝 z) := by
  obtain ⟨z, hz⟩ := hy
  let : Nonempty I := ⟨h.fiberHomeomorph.symm ⟨z, hz⟩⟩
  let : DiscreteTopology I := h.1
  let e := h.toTrivialization'
  have he : y ∈ e.baseSet := h.2.choose_spec.1
  obtain ⟨i, hi, H⟩ := B.mem_iff.mp (hl (e.open_baseSet.mem_nhds he))
  have hs : MapsTo f (s i) e.source := fun _ hx => e.mem_source.mpr (H hx)
  have hc : ContinuousOn (fun x => (e (f x)).2) (s i) :=
    (e.toOpenPartialHomeomorph.continuousOn.comp (hf i hi) hs).snd
  obtain ⟨a, -, ha⟩ := (hpc i hi).eqOn_const_of_mapsTo IsDiscrete.univ hc
    (mapsTo_univ _ _) univ_nonempty
  let t := e.toOpenPartialHomeomorph
  have ht : (y, a) ∈ t.target := e.mem_target.mpr he
  refine ⟨t.symm (y, a), e.proj_symm_apply ht, ?_⟩
  refine ((t.continuousAt_symm ht).tendsto.comp (hl.prodMk_nhds (tendsto_const_nhds
    (x := a)))).congr' (eventually_of_mem (B.mem_of_mem hi) fun x hx => ?_)
  have hpair : (π (f x), a) = e (f x) :=
    Prod.ext (e.coe_fst (hs hx)).symm (ha hx).symm
  change t.symm (π (f x), a) = f x
  rw [hpair]
  exact t.left_inv (hs hx)
