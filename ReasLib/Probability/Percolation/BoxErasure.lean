/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Combinatorics.SimpleGraph.LatticeBox
public import ReasLib.Probability.Distributions.SetBernoulli
public import ReasLib.Probability.Percolation.Bond
public import ReasLib.Probability.Percolation.Cluster
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

/-!
# Erasing bonds inside a lattice box

An open connection from inside a box to its exterior reaches a shell vertex
whose connection to the exterior survives deleting the internal bonds. If
an infinite cluster meets the inner box, some reachable shell vertex still
has an infinite cluster after the deletion.

Deleting a fixed edge set and restricting to that set are measurable maps on
configurations. Under the lattice Bernoulli law, prescribing the pattern on
the deleted set is independent of any measurable event evaluated after deletion.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 2.
-/

public section

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped unitInterval

universe u

variable {Ω : Type u} {d : ℕ}

/-- An infinite open cluster contains a vertex outside any given lattice box. -/
lemma exists_connected_outside_box_of_infinite_cluster
    (openEdges : Ω → Set (Sym2 (LatticePoint d))) (ω : Ω) {x : LatticePoint d} {L : ℕ}
    (hinf : Set.Infinite (openCluster (bondConnectionEvent openEdges) x ω)) :
    ∃ y : LatticePoint d, y ∉ boxVertices d L ∧ ω ∈ bondConnectionEvent openEdges x y := by
  have hnot_subset :
      ¬ openCluster (bondConnectionEvent openEdges) x ω ⊆ boxVertices d L := by
    intro hsubset
    exact ((boxVertices_finite d L).subset hsubset).not_infinite hinf
  rcases Set.not_subset.mp hnot_subset with ⟨y, hyCluster, hyOut⟩
  -- Proof comment: any witness outside the finite box already gives the required connection.
  refine ⟨y, hyOut, ?_⟩
  exact (openCluster_mem_iff _ _ _ _).mp hyCluster

/-- An open connection from inside a positive-radius box to an outside vertex gives a reachable
shell vertex whose connection to the outside survives deleting the internal bonds. -/
lemma exists_boundaryShell_of_connected_outside_box
    {L : ℕ} {cfg : Set (Sym2 (LatticePoint d))} {x y : LatticePoint d}
    (hL : 0 < L)
    (hx : x ∈ boxVertices d L)
    (hy : y ∉ boxVertices d L)
    (hxy : cfg ∈ bondConnectionEvent (fun s : Set (Sym2 (LatticePoint d)) ↦ s) x y) :
    ∃ z ∈ boundaryShell d L,
      cfg ∈ bondConnectionEvent (fun s : Set (Sym2 (LatticePoint d)) ↦ s) x z ∧
      cfg ∈ bondConnectionEvent (fun s : Set (Sym2 (LatticePoint d)) ↦ s \ boxEdges d L) z y := by
  classical
  let Gcfg : SimpleGraph (LatticePoint d) :=
    openBondGraph (fun s : Set (Sym2 (LatticePoint d)) ↦ s) cfg
  rcases hxy with ⟨p⟩
  let q : Gcfg.Path x y := p.toPath
  let r : Gcfg.Walk y x := ((q : Gcfg.Walk x y)).reverse
  let sBox : Finset (LatticePoint d) := (boxVertices_finite d L).toFinset
  have hboxNonempty : {u ∈ sBox | u ∈ r.support}.Nonempty := by
    refine ⟨x, Finset.mem_filter.mpr ?_⟩
    exact ⟨(boxVertices_finite d L).mem_toFinset.mpr hx, r.end_mem_support⟩
  obtain ⟨z, hzBoxFin, hzSupport, hzfirst⟩ :=
    r.exists_mem_support_forall_mem_support_imp_eq sBox hboxNonempty
  have hzBox : z ∈ boxVertices d L :=
    (boxVertices_finite d L).mem_toFinset.mp hzBoxFin
  let rTake : Gcfg.Walk y z := r.takeUntil z hzSupport
  let tail : Gcfg.Walk z y := rTake.reverse
  have hy_ne_z : y ≠ z := by
    intro hyz
    exact hy (hyz ▸ hzBox)
  have hrTake_not_nil : ¬ rTake.Nil := by
    simpa [rTake, SimpleGraph.Walk.nil_takeUntil] using hy_ne_z
  have htail_not_nil : ¬ tail.Nil := by
    simpa only [tail, SimpleGraph.Walk.nil_reverse] using hrTake_not_nil
  have htailAdj : Gcfg.Adj z tail.snd := by
    exact SimpleGraph.Walk.adj_snd htail_not_nil
  have htailSnd_ne : tail.snd ≠ z := htailAdj.ne.symm
  have htailSnd_out : tail.snd ∉ boxVertices d L := by
    intro hIn
    have hInFin : tail.snd ∈ sBox := (boxVertices_finite d L).mem_toFinset.mpr hIn
    have hInTake : tail.snd ∈ rTake.support := by
      simpa [tail, SimpleGraph.Walk.support_reverse] using tail.getVert_mem_support 1
    exact htailSnd_ne (hzfirst (tail.snd) hInFin hInTake)
  have htailAdjLattice : (latticeGraph d).Adj z tail.snd := by
    change (SimpleGraph.fromEdgeSet (cfg ∩ (latticeGraph d).edgeSet)).Adj z tail.snd at htailAdj
    rw [SimpleGraph.fromEdgeSet_adj] at htailAdj
    simpa [SimpleGraph.mem_edgeSet] using htailAdj.1.2
  have hzShell : z ∈ boundaryShell d L :=
    mem_boundaryShell_of_adj_outside_box (d := d) hL hzBox htailSnd_out htailAdjLattice
  have hzSupport_q : z ∈ (q : Gcfg.Walk x y).support := by
    simpa [r, SimpleGraph.Walk.support_reverse] using hzSupport
  have hxzReach : Gcfg.Reachable x z := by
    -- Proof comment: the prefix of the witness path up to the shell vertex still connects `x`
    -- to `z`.
    exact ((q : Gcfg.Walk x y).takeUntil z hzSupport_q).reachable
  have htailNoBoxEdges : ∀ e, e ∈ tail.edges → e ∉ boxEdges d L := by
    intro e he hed
    rcases hed with ⟨u, huBox, v, hvBox, rfl, huvAdj⟩
    have huInTake : u ∈ rTake.support := by
      simpa [tail, SimpleGraph.Walk.support_reverse] using tail.fst_mem_support_of_mem_edges he
    have hvInTake : v ∈ rTake.support := by
      simpa [tail, SimpleGraph.Walk.support_reverse] using tail.snd_mem_support_of_mem_edges he
    have huEq : u = z := hzfirst u ((boxVertices_finite d L).mem_toFinset.mpr huBox) huInTake
    have hvEq : v = z := hzfirst v ((boxVertices_finite d L).mem_toFinset.mpr hvBox) hvInTake
    subst u
    subst v
    exact (latticeGraph d).loopless.irrefl z huvAdj
  have hdeleteEq :
      Gcfg.deleteEdges (boxEdges d L) =
        openBondGraph (fun s : Set (Sym2 (LatticePoint d)) ↦ s \ boxEdges d L) cfg := by
    change
      (SimpleGraph.fromEdgeSet (cfg ∩ (latticeGraph d).edgeSet)).deleteEdges (boxEdges d L) =
        SimpleGraph.fromEdgeSet ((cfg \ boxEdges d L) ∩ (latticeGraph d).edgeSet)
    rw [SimpleGraph.deleteEdges_fromEdgeSet]
    have hsetEq :
        (cfg ∩ (latticeGraph d).edgeSet) \ boxEdges d L =
          (cfg \ boxEdges d L) ∩ (latticeGraph d).edgeSet := by
      ext e
      simp only [Set.mem_sdiff, Set.mem_inter_iff]
      exact and_right_comm
    rw [hsetEq]
  have hzyReach :
      (openBondGraph (fun s : Set (Sym2 (LatticePoint d)) ↦ s \ boxEdges d L) cfg).Reachable z y := by
    have hReachDelete : (Gcfg.deleteEdges (boxEdges d L)).Reachable z y :=
      (tail.toDeleteEdges (boxEdges d L) htailNoBoxEdges).reachable
    rwa [hdeleteEq] at hReachDelete
  refine ⟨z, hzShell, ?_, ?_⟩
  · exact hxzReach
  · exact hzyReach

/-- An infinite cluster meeting `B_{L-1}` yields a shell vertex whose erased-box cluster is still
infinite. -/
lemma existsBoundaryShellInfiniteErasedClusterOfInfiniteCluster
    {L : ℕ} {cfg : Set (Sym2 (LatticePoint d))} {x : LatticePoint d}
    (hL : 0 < L)
    (hx : x ∈ boxVertices d (L - 1))
    (hinf :
      Set.Infinite
        (openCluster
          (bondConnectionEvent (fun s : Set (Sym2 (LatticePoint d)) ↦ s)) x cfg)) :
    ∃ z ∈ boundaryShell d L,
      cfg ∈ bondConnectionEvent (fun s : Set (Sym2 (LatticePoint d)) ↦ s) x z ∧
      Set.Infinite
        (openCluster
          (bondConnectionEvent (fun s : Set (Sym2 (LatticePoint d)) ↦ s \ boxEdges d L)) z cfg) := by
  classical
  let eraseOpen : Set (Sym2 (LatticePoint d)) → Set (Sym2 (LatticePoint d)) :=
    fun s ↦ s \ boxEdges d L
  let shellRoots : Set (LatticePoint d) :=
    {z | z ∈ boundaryShell d L ∧
      cfg ∈ bondConnectionEvent (fun s : Set (Sym2 (LatticePoint d)) ↦ s) x z}
  have hxL : x ∈ boxVertices d L :=
    boxVertices_mono (d := d) (L := L - 1) (M := L) (Nat.sub_le _ _) hx
  by_contra hno
  have hfiniteShellRoots : shellRoots.Finite :=
    (boundaryShell_finite d L).subset fun _ hz ↦ hz.1
  have hfiniteShellUnion :
      (⋃ z ∈ shellRoots,
        openCluster (bondConnectionEvent eraseOpen) z cfg).Finite := by
    refine hfiniteShellRoots.biUnion ?_
    intro z hz
    have hz' : z ∈ boundaryShell d L ∧
        cfg ∈ bondConnectionEvent (fun s : Set (Sym2 (LatticePoint d)) ↦ s) x z := by
      simpa [shellRoots] using hz
    have hzfinite :
        (openCluster (bondConnectionEvent eraseOpen) z cfg).Finite := by
      apply Set.not_infinite.mp
      intro hzinf
      exact hno ⟨z, hz'.1, hz'.2, hzinf⟩
    exact hzfinite
  have hcover :
      openCluster
          (bondConnectionEvent (fun s : Set (Sym2 (LatticePoint d)) ↦ s)) x cfg ⊆
        boxVertices d L ∪
          ⋃ z ∈ shellRoots, openCluster (bondConnectionEvent eraseOpen) z cfg := by
    intro y hyCluster
    by_cases hyIn : y ∈ boxVertices d L
    · exact Or.inl hyIn
    · have hxy :
          cfg ∈ bondConnectionEvent (fun s : Set (Sym2 (LatticePoint d)) ↦ s) x y := by
        simpa [openCluster_mem_iff] using hyCluster
      rcases exists_boundaryShell_of_connected_outside_box
          (d := d) (L := L) (cfg := cfg) (x := x) (y := y) hL hxL hyIn hxy with
        ⟨z, hzShell, hxz, hzy⟩
      refine Or.inr <| Set.mem_iUnion.mpr ⟨z, Set.mem_iUnion.mpr ?_⟩
      refine ⟨by simpa [shellRoots] using And.intro hzShell hxz, ?_⟩
      simpa [openCluster_mem_iff] using hzy
  have hfiniteCluster :
      (openCluster
          (bondConnectionEvent (fun s : Set (Sym2 (LatticePoint d)) ↦ s)) x cfg).Finite :=
    ((boxVertices_finite d L).union hfiniteShellUnion).subset hcover
  -- Proof comment: if every shell-rooted erased cluster were finite, then the original cluster
  -- would sit inside a finite union of finite sets.
  exact hfiniteCluster.not_infinite hinf

/-- Deleting a fixed family of edges from a configuration is measurable on the canonical
configuration space. -/
lemma measurable_eraseEdges_config
    (F : Set (Sym2 (LatticePoint d))) :
    Measurable (fun cfg : Set (Sym2 (LatticePoint d)) ↦ cfg \ F) :=
  measurable_set_sdiff_const F

/-- Intersecting a configuration with a fixed edge set is measurable on the canonical
configuration space. -/
lemma measurable_interEdges_config
    (F : Set (Sym2 (LatticePoint d))) :
    Measurable (fun cfg : Set (Sym2 (LatticePoint d)) ↦ cfg ∩ F) :=
  measurable_set_inter_const F

/-- Under the lattice bond Bernoulli law, prescribing a pattern on the block F is independent
of any measurable event evaluated after erasing F. -/
lemma eraseEdgesPreimage_inter_finitePattern_eq_mul
    (p : unitInterval)
    {F A : Set (Sym2 (LatticePoint d))}
    {E0 : Set (Set (Sym2 (LatticePoint d)))}
    (hE0 : MeasurableSet E0) :
    ProbabilityTheory.setBernoulli (latticeGraph d).edgeSet p
      (((fun cfg : Set (Sym2 (LatticePoint d)) ↦ cfg \ F) ⁻¹' E0) ∩
        {cfg | cfg ∩ F = A}) =
      ProbabilityTheory.setBernoulli (latticeGraph d).edgeSet p
        ((fun cfg : Set (Sym2 (LatticePoint d)) ↦ cfg \ F) ⁻¹' E0) *
      ProbabilityTheory.setBernoulli (latticeGraph d).edgeSet p {cfg | cfg ∩ F = A} :=
  setBernoulli_sdiff_preimage_inter_pattern (latticeGraph d).edgeSet p hE0
