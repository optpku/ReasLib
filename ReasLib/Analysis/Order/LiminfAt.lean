/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.MetricSpace.Basic
import ReasLib.Topology.Filter.NetConvergence

/-!
# Neighborhood limit inferiors

The limit inferior of an extended-real-valued function at a point is taken along its
neighborhood filter. It equals the least limit inferior obtained along nets converging
to the point. In a metric space, the same least value is attained along a convergent
sequence.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory
  in Hilbert Spaces*, Chapter 1.
-/

open Filter

universe u v

variable {X : Type u}

namespace ERealFunction

/-- The limit inferior of an extended-real-valued function `f` at `x` is its filter limit
inferior along the neighborhood filter `nhds x`. -/
public noncomputable abbrev liminfAt [TopologicalSpace X] (f : X → EReal)
    (x : X) : EReal :=
  Filter.liminf f (nhds x)

/-- The set of limit inferior values of `f` along nets converging to `x`, indexed by nonempty
directed preorders. -/
@[expose] public def netLiminfValuesAt [TopologicalSpace X] (f : X → EReal) (x : X) :
    Set EReal :=
  {r | ∃ (A : Type (max u v)) (_ : Preorder A) (_ : IsDirectedOrder A) (_ : Nonempty A)
      (ξ : A → X), Tendsto ξ atTop (nhds x) ∧ liminf (f ∘ ξ) atTop = r}

/-- In any topological space, the neighborhood limit inferior of an extended-real-valued
function at `x` is the least limit inferior along nets converging to `x`. It is attained
by a net whose pushed-forward tail filter is exactly `nhds x`. -/
public theorem isLeast_netLiminfValuesAt [TopologicalSpace X] (f : X → EReal) (x : X) :
    IsLeast (netLiminfValuesAt.{u, v} f x) (liminfAt f x) := by
  constructor
  · obtain ⟨A, hOrder, hDirected, hNonempty, ξ, hMap⟩ :=
      Filter.exists_net_map_atTop_eq_nhds.{u, v} x
    refine ⟨A, hOrder, hDirected, hNonempty, ξ, hMap.le, ?_⟩
    rw [Filter.liminf_comp, hMap]
  · intro r hr
    obtain ⟨A, _, _, _, ξ, hξ, rfl⟩ := hr
    exact hξ.liminf_le_liminf_comp

end ERealFunction

/-- The set of EReal limit inferior values obtained along sequences converging to `x`. -/
public def sequentialLiminfValuesAt [TopologicalSpace X] (f : X → EReal) (x : X) :
    Set EReal :=
  {r | ∃ u : ℕ → X, Tendsto u atTop (nhds x) ∧ liminf (f ∘ u) atTop = r}

private theorem clusterPt_liminf_map_nhds [TopologicalSpace X] (f : X → EReal) (x : X) :
    ClusterPt (liminf f (nhds x)) (map f (nhds x)) := by
  let L := liminf f (nhds x)
  rcases eq_or_ne L ⊤ with htop | htop
  · rw [clusterPt_iff_frequently]
    intro s hs
    have hs_top : s ∈ nhds (⊤ : EReal) := by
      simpa [L, htop] using hs
    rcases EReal.nhds_top_basis.mem_iff.1 hs_top with ⟨a, -, ha⟩
    have hgt : ∀ᶠ y in nhds x, (a : EReal) < f y := by
      have : (a : EReal) < liminf f (nhds x) := by
        simp [L, htop]
      exact eventually_lt_of_lt_liminf this
    have hmem : ∀ᶠ z in map f (nhds x), z ∈ Set.Ioi (a : EReal) := by
      simpa [Filter.Eventually, mem_map'] using hgt
    exact hmem.frequently.mono fun z hz ↦ ha hz
  · rcases eq_or_ne L ⊥ with hbot | hbot
    · rw [clusterPt_iff_frequently]
      intro s hs
      have hs_bot : s ∈ nhds (⊥ : EReal) := by
        simpa [L, hbot] using hs
      rcases EReal.nhds_bot_basis.mem_iff.1 hs_bot with ⟨a, -, ha⟩
      have hlt : ∃ᶠ y in nhds x, f y < (a : EReal) := by
        have : liminf f (nhds x) < (a : EReal) := by
          simp [L, hbot]
        exact frequently_lt_of_liminf_lt (by isBoundedDefault) this
      have hmem : ∃ᶠ z in map f (nhds x), z ∈ Set.Iio (a : EReal) := by
        simpa [Filter.Frequently, Filter.Eventually, mem_map'] using hlt
      exact hmem.mono fun z hz ↦ ha hz
    · have hLfin : ((L.toReal : EReal) = L) := EReal.coe_toReal htop hbot
      have hbasis : (nhds L).HasBasis
          (fun p : ℝ × ℝ ↦ p.1 < L.toReal ∧ L.toReal < p.2)
          (fun p ↦ Set.Ioo (p.1 : EReal) (p.2 : EReal)) := by
        rw [← hLfin, EReal.nhds_coe]
        simpa [EReal.image_coe_Ioo] using
          (Filter.HasBasis.map (fun r : ℝ ↦ (r : EReal)) (nhds_basis_Ioo L.toReal))
      rw [clusterPt_iff_frequently]
      intro s hs
      rcases hbasis.mem_iff.mp hs with ⟨p, hp, hps⟩
      have hgt : ∀ᶠ y in nhds x, (p.1 : EReal) < f y := by
        have hp1 : (p.1 : EReal) < L := by
          calc
            (p.1 : EReal) < (L.toReal : EReal) := by exact_mod_cast hp.1
            _ = L := hLfin
        have : (p.1 : EReal) < liminf f (nhds x) := by simpa [L] using hp1
        exact eventually_lt_of_lt_liminf this
      have hlt : ∃ᶠ y in nhds x, f y < (p.2 : EReal) := by
        have hp2 : L < (p.2 : EReal) := by
          calc
            L = (L.toReal : EReal) := hLfin.symm
            _ < (p.2 : EReal) := by exact_mod_cast hp.2
        have : liminf f (nhds x) < (p.2 : EReal) := by simpa [L] using hp2
        exact frequently_lt_of_liminf_lt (by isBoundedDefault) this
      exact (hlt.and_eventually hgt).mono fun y hy ↦ hps ⟨hy.2, hy.1⟩

private theorem liminf_mem_sequentialLiminfValuesAt [MetricSpace X] (f : X → EReal) (x : X) :
    liminf f (nhds x) ∈ sequentialLiminfValuesAt f x := by
  let L := liminf f (nhds x)
  have hcluster : ClusterPt L (map f (nhds x)) := by
    simpa [L] using clusterPt_liminf_map_nhds f x
  have hne : NeBot (nhds x ⊓ comap f (nhds L)) := by
    have hmap : NeBot (map f (comap f (nhds L) ⊓ nhds x)) := by
      rw [show map f (comap f (nhds L) ⊓ nhds x) = nhds L ⊓ map f (nhds x) by
        simpa [inf_comm] using (Filter.push_pull' f (nhds x) (nhds L))]
      simpa [ClusterPt] using hcluster
    have hsource : NeBot (comap f (nhds L) ⊓ nhds x) := NeBot.of_map hmap
    simpa [inf_comm] using hsource
  -- Local instance justification (proof-local temporary data): needed by sequence extraction.
  haveI : NeBot (nhds x ⊓ comap f (nhds L)) := hne
  rcases exists_seq_tendsto (nhds x ⊓ comap f (nhds L)) with ⟨u, hu⟩
  have hu' := tendsto_inf.1 hu
  refine ⟨u, hu'.1, ?_⟩
  have hfu : Tendsto (f ∘ u) atTop (nhds L) := by
    simpa [tendsto_iff_comap, Function.comp, comap_comap] using hu'.2
  simpa [L] using hfu.liminf_eq

private theorem liminfAt_le_of_mem_sequentialLiminfValuesAt [TopologicalSpace X] (f : X → EReal)
    (x : X) {r : EReal} (hr : r ∈ sequentialLiminfValuesAt f x) :
    liminf f (nhds x) ≤ r := by
  rcases hr with ⟨u, hu, rfl⟩
  calc
    liminf f (nhds x) ≤ liminf f (map u atTop) := Filter.liminf_le_liminf_of_le hu
    _ = liminf (f ∘ u) atTop := by rw [Filter.liminf_comp]

-- The lower bound follows from monotonicity of `Filter.liminf` under a convergent sequence.
-- For the reverse inequality, shrinking metric neighborhoods provide points whose function
-- values approximate each neighborhood infimum; the resulting sequence converges to `x`.
/-- In a metric space, the neighborhood liminf is the least liminf along sequences converging to `x`. -/
public theorem liminfAt_isLeast_sequentialLiminfValues [MetricSpace X] (f : X → EReal)
    (x : X) : IsLeast (sequentialLiminfValuesAt f x) (liminf f (nhds x)) := by
  exact ⟨liminf_mem_sequentialLiminfValuesAt f x, fun r hr ↦
    liminfAt_le_of_mem_sequentialLiminfValuesAt f x hr⟩
