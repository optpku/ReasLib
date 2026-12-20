/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ze Yuan, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicTopology.UniversalCover.Topology
public import ReasLib.Topology.Covering.Universal
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Existence of universal covers

For a connected, locally path-connected, semilocally simply connected space, the
endpoint projection from the space of homotopy classes of paths starting at a
fixed basepoint is a universal covering map.

Over a suitable open neighborhood, the endpoint projection restricts to a
homeomorphism on each of the disjoint open sheets indexed by the fiber. Lifting
a path via its initial segments shows that the total space is path connected
and that the induced map on fundamental groups has trivial image at the
constant path class. The theorem `exists_universalCoveringMap` packages the
projection as a map over the base space.

## References

* J. Peter May, *A Concise Course in Algebraic Topology*, Section 3.8.
-/

@[expose] public section

universe u

open CategoryTheory
open Path.Homotopic.Quotient
open TopologicalSpace.OpenNhdsOf
open scoped FundamentalGroup unitInterval

variable {B : Type u} [TopologicalSpace B]

namespace UniversalCover

/-- If two basic sheets over the same suitable neighborhood meet, then
their indexing path classes coincide. -/
private theorem basicSheet_eq_of_inter
    {b0 : B} {q₁ q₂ : universalCoverCandidate (B := B) b0}
    (U : TopologicalSpace.OpenNhdsOf q₁.1) (hU : IsSuitableForUniversalCover U)
    (hq₂ : q₂.1 = q₁.1)
    {r : universalCoverCandidate (B := B) b0}
    (hr₁ : r ∈ basicSet q₁ U)
    (hr₂ : r ∈ basicSet q₂ (hq₂ ▸ U)) :
    q₁ = q₂ := by
  cases q₁ with
  | mk x γ₁ =>
      cases q₂ with
      | mk x' γ₂ =>
          dsimp at hq₂
          subst hq₂
          dsimp at hr₁ hr₂ ⊢
          rcases hr₁ with ⟨y₁, c₁, rfl⟩
          rcases hr₂ with ⟨y₂, c₂, hEq⟩
          have hy : y₁ = y₂ := by
            -- The first coordinates of the common point force the two endpoints in `U` to agree.
            apply Subtype.ext
            exact Sigma.mk.inj_iff.mp hEq |>.1
          subst hy
          have hpaths :
              (γ₁.trans ((mk c₁).map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, B)))) =
                (γ₂.trans ((mk c₂).map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, B)))) := by
            -- Once the endpoints match, the common point identifies the two concatenated classes.
            exact eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
          have hright_same :
              (γ₂.trans ((mk c₁).map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, B)))) =
                (γ₂.trans ((mk c₂).map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, B)))) := by
            -- Trivial monodromy in `U` lets us replace the chosen path to the common endpoint.
            have hsigma :
                (⟨y₁.1, γ₂.trans ((mk c₁).map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, B)))⟩ :
                  universalCoverCandidate (B := B) b0) =
                  ⟨y₁.1, γ₂.trans ((mk c₂).map (⟨Subtype.val, continuous_subtype_val⟩ :
                    C(U, B)))⟩ :=
              pathClass_eq_of_paths
                (B := B) (b0 := b0) (q := ⟨x', γ₂⟩) U hU.2 y₁ c₁ c₂
            exact eq_of_heq (Sigma.mk.inj_iff.mp hsigma).2
          let α : Path.Homotopic.Quotient x' y₁.1 :=
            ((mk c₁).map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, B)))
          have hcommon : γ₁.trans α = γ₂.trans α := by
            -- Replace the right-hand extension by the same endpoint path class on both sides.
            simpa [α] using hpaths.trans hright_same.symm
          have hγ : γ₁ = γ₂ := by
            -- Cancel the common suffix by composing with its inverse.
            calc
              γ₁ = (γ₁.trans α).trans α.symm := by
                rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
                  Path.Homotopic.Quotient.trans_refl]
              _ = (γ₂.trans α).trans α.symm := by rw [hcommon]
              _ = γ₂ := by
                rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
                  Path.Homotopic.Quotient.trans_refl]
          simp [hγ]

/-- A point in the fiber of the endpoint projection over `b` has endpoint `b`. -/
private theorem fiber_point_eq
    [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B]
    {b0 b : B}
    (q : projectionMap (B := B) b0 ⁻¹' ({b} : Set B)) :
    q.1.1 = b := by
  simpa only [Set.mem_preimage, projectionMap_apply, Set.mem_singleton_iff] using q.2

/-- Inside the fiber over `b`, a suitable sheet centered at `q` meets
that fiber only at the point `q`. -/
private theorem fiber_singleton_eq_sheet_inter
    [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B]
    {b0 b : B} (q : universalCoverCandidate (B := B) b0)
    (U : TopologicalSpace.OpenNhdsOf q.1) (hU : IsSuitableForUniversalCover U) (hq : q.1 = b) :
    { x : projectionMap (B := B) b0 ⁻¹' ({b} : Set B) |
        x.1 ∈ basicSet q U } =
      {⟨q, by simp [hq]⟩} := by
  ext x
  constructor
  · intro hx
    have hx' : x.1.1 = q.1 := by
      calc
        x.1.1 = b := fiber_point_eq (B := B) x
        _ = q.1 := hq.symm
    have hxself :
        x.1 ∈ basicSet x.1 (hx' ▸ U) := by
      -- Every point lies in the basic sheet indexed by itself.
      exact mem_basicSet_self x.1 (hx' ▸ U)
    have hqx : q = x.1 := by
      -- If two sheets over the same suitable neighborhood meet in a fiber point, they agree.
      exact basicSheet_eq_of_inter
        (B := B) (b0 := b0) (q₁ := q) (q₂ := x.1) U hU hx' hx hxself
    exact Set.mem_singleton_iff.mpr (Subtype.ext hqx.symm)
  · rintro rfl
    -- The center point belongs to its own sheet via the constant path.
    exact mem_basicSet_self q U

/-- The endpoint projection from the path-class model is surjective,
since any basepoint can be reached by a path from the chosen origin `b0`. -/
theorem surjective_projectionMap
    [ConnectedSpace B] [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B] (b0 : B) :
    Function.Surjective (projectionMap (B := B) b0) := by
  intro x
  -- Represent `x` by the class of any path from `b0` to `x`.
  refine ⟨⟨x, Path.Homotopic.Quotient.mk ((@PathConnectedSpace.joined B _
    PathConnectedSpace.of_locallyPathConnectedSpace b0 x).somePath)⟩, rfl⟩

/-- The sheet centered at a fiber point is obtained by transporting the
chosen suitable neighborhood along the endpoint equality of that fiber point. -/
private def centerSheet
    [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B]
    {b0 b : B} (q : projectionMap (B := B) b0 ⁻¹' ({b} : Set B))
    (U : TopologicalSpace.OpenNhdsOf b) :
    Set (universalCoverCandidate (B := B) b0) :=
  basicSet q.1
    (Eq.ndrec U (fiber_point_eq (B := B) q).symm)

/-- Suitability is preserved when an open neighborhood is transported along an equality
of basepoints. -/
private theorem isSuitable_ndrec
    [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B]
    {x y : B} (h : x = y) (U : TopologicalSpace.OpenNhdsOf y)
    (hU : IsSuitableForUniversalCover U) :
    IsSuitableForUniversalCover (Eq.ndrec U h.symm) := by
  -- Suitability depends only on the underlying open neighborhood and the identified basepoint.
  subst h
  simpa using hU

/-- Successive transports of an open neighborhood along endpoint
equalities compose in the expected way. -/
private theorem openNhdsOf_ndrec_trans
    {x y z : B} (hxy : y = x) (hxz : x = z) (U : TopologicalSpace.OpenNhdsOf z) :
    Eq.ndrec (Eq.ndrec U hxz.symm) hxy.symm = Eq.ndrec U (hxy.trans hxz).symm := by
  -- Collapse the two transports after identifying all three endpoints.
  subst hxy
  subst hxz
  rfl

/-- Every point over a suitable neighborhood belongs to one of the
centered sheets indexed by the fiber over the neighborhood basepoint. -/
private theorem centerSheet_cover
    [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B]
    {b0 b : B} (U : TopologicalSpace.OpenNhdsOf b) (hU : IsSuitableForUniversalCover U)
    {r : universalCoverCandidate (B := B) b0} (hr : r.1 ∈ (U : Set B)) :
    ∃ q : projectionMap (B := B) b0 ⁻¹' ({b} : Set B),
      r ∈ centerSheet (B := B) q U := by
  let i : C(U, B) := (⟨Subtype.val, continuous_subtype_val⟩ : C(U, B))
  let bU : U := ⟨b, U.mem⟩
  let rU : U := ⟨r.1, hr⟩
  let c : Path bU rU := (hU.1.joinedIn b U.mem r.1 hr).joined_subtype.somePath
  let q : universalCoverCandidate (B := B) b0 :=
    ⟨b, r.2.trans (((mk c).map i).symm)⟩
  let qf : projectionMap (B := B) b0 ⁻¹' ({b} : Set B) :=
    ⟨q, by simp [q]⟩
  refine ⟨qf, ?_⟩
  simp [centerSheet, qf, q]
  refine ⟨⟨r.1, hr⟩, c, ?_⟩
  apply Sigma.ext
  · rfl
  · -- Cancelling the path inside `U` returns the original path class at `r`.
    dsimp [q]
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]

/-- On a fixed suitable neighborhood, two points in the same centered
sheet are equal as soon as they have the same projection to the base. -/
private theorem injOn_centerSheet
    [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B]
    {b0 b : B} (U : TopologicalSpace.OpenNhdsOf b) (hU : IsSuitableForUniversalCover U)
    (q : projectionMap (B := B) b0 ⁻¹' ({b} : Set B)) :
    (centerSheet (B := B) q U).InjOn
      (projectionMap (B := B) b0) := by
  have hq : q.1.1 = b := fiber_point_eq (B := B) q
  have hUq : IsSuitableForUniversalCover (Eq.ndrec U hq.symm) := by
    -- Reindex the same suitable neighborhood so it is based at the endpoint of `q`.
    exact isSuitable_ndrec (B := B) hq U hU
  intro r₁ hr₁ r₂ hr₂ hp
  have hr₁' : r₁ ∈ basicSet q.1 (Eq.ndrec U hq.symm) := by
    simpa [centerSheet] using hr₁
  have hr₂' : r₂ ∈ basicSet q.1 (Eq.ndrec U hq.symm) := by
    simpa [centerSheet] using hr₂
  rcases hr₁' with ⟨y₁, c₁, rfl⟩
  rcases hr₂' with ⟨y₂, c₂, rfl⟩
  dsimp [projectionMap] at hp
  have hy : y₁ = y₂ := Subtype.ext hp
  subst hy
  -- Over a suitable neighborhood, equal endpoints force equal path classes in one sheet.
  exact pathClass_eq_of_paths
    (B := B) (b0 := b0) (q := q.1) (Eq.ndrec U hq.symm) hUq.2 y₁ c₁ c₂

/-- A centered sheet is open, since after transporting the indexing
neighborhood to the fiber point it is just an ordinary suitable basic sheet. -/
private theorem isOpen_centerSheet
    [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B]
    {b0 b : B} (U : TopologicalSpace.OpenNhdsOf b) (hU : IsSuitableForUniversalCover U)
    (q : projectionMap (B := B) b0 ⁻¹' ({b} : Set B)) :
    IsOpen (centerSheet (B := B) q U) := by
  have hq : q.1.1 = b := fiber_point_eq (B := B) q
  let Uq : TopologicalSpace.OpenNhdsOf q.1.1 := Eq.ndrec U hq.symm
  have hUq : IsSuitableForUniversalCover Uq := by
    -- Suitability is unchanged by transporting the same open neighborhood to the sheet center.
    exact isSuitable_ndrec (B := B) hq U hU
  -- After rewriting the transported neighborhood, the centered sheet is a basic open set.
  simpa [centerSheet, Uq] using
    isOpen_basicSet (B := B) q.1 Uq hUq

/-- The endpoint projection is surjective on each centered sheet over a
suitable neighborhood. -/
private theorem surjOn_centerSheet
    [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B]
    {b0 b : B} (U : TopologicalSpace.OpenNhdsOf b) (hU : IsSuitableForUniversalCover U)
    (q : projectionMap (B := B) b0 ⁻¹' ({b} : Set B)) :
    (centerSheet (B := B) q U).SurjOn
      (projectionMap (B := B) b0) (U : Set B) := by
  rcases q with ⟨q, hqmem⟩
  have hq : q.1 = b := by
    -- Unpack the fiber condition to identify the center point with the neighborhood basepoint.
    simpa [projectionMap] using hqmem
  subst hq
  -- After the endpoint rewrite, the centered sheet is the ordinary suitable basic sheet.
  simpa [centerSheet] using
    surjOn_basicSet (B := B) (q := q) U hU

/-- Centered sheets over one suitable neighborhood are pairwise
disjoint. -/
private theorem centerSheets_pairwise_disjoint
    [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B]
    {b0 b : B} (U : TopologicalSpace.OpenNhdsOf b) (hU : IsSuitableForUniversalCover U) :
    Pairwise
      (fun q₁ q₂ : projectionMap (B := B) b0 ⁻¹' ({b} : Set B) ↦
        Disjoint (centerSheet (B := B) q₁ U)
          (centerSheet (B := B) q₂ U)) := by
  intro q₁ q₂ hne
  refine Set.disjoint_left.2 ?_
  intro r hr₁ hr₂
  have hq₁ : q₁.1.1 = b := fiber_point_eq (B := B) q₁
  have hq₂ : q₂.1.1 = b := fiber_point_eq (B := B) q₂
  have hU₁ : IsSuitableForUniversalCover (Eq.ndrec U hq₁.symm) := by
    -- Reindex the fixed suitable neighborhood at the first sheet center.
    exact isSuitable_ndrec (B := B) hq₁ U hU
  have hr₁' : r ∈ basicSet q₁.1 (Eq.ndrec U hq₁.symm) := by
    simpa [centerSheet] using hr₁
  have hr₂' : r ∈ basicSet q₂.1 (Eq.ndrec U hq₂.symm) := by
    simpa [centerSheet] using hr₂
  have hendpoint : q₂.1.1 = q₁.1.1 := hq₂.trans hq₁.symm
  have htransport :
      hendpoint ▸ (Eq.ndrec U hq₁.symm) = Eq.ndrec U hq₂.symm := by
    -- Both ways of transporting the original neighborhood to the second endpoint agree.
    simpa [hendpoint] using
      (openNhdsOf_ndrec_trans (B := B) hendpoint hq₁ U)
  have hr₂'' : r ∈ basicSet q₂.1 (hendpoint ▸ (Eq.ndrec U hq₁.symm)) := by
    -- Rewrite the second centered-sheet membership to the common neighborhood based at `q₁`.
    simpa [htransport] using hr₂'
  have hsame :
      q₁.1 = q₂.1 := by
    -- A point lying in both centered sheets forces the two indexing path classes to coincide.
    exact
      basicSheet_eq_of_inter (B := B) (b0 := b0)
        (q₁ := q₁.1) (q₂ := q₂.1) (Eq.ndrec U hq₁.symm) hU₁ hendpoint hr₁' hr₂''
  exact hne (Subtype.ext hsame)

/-- Each fiber of the path-class projection is discrete, because a
suitable sheet cuts out a singleton around each fiber point. -/
instance instDiscreteTopologyFiber
    [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B]
    {b0 b : B} :
    DiscreteTopology (projectionMap (B := B) b0 ⁻¹' ({b} : Set B)) := by
  rcases exists_suitable_neighborhood (B := B) b with ⟨U, hU⟩
  refine discreteTopology_iff_isOpen_singleton.mpr ?_
  intro q
  have hq : q.1.1 = b := fiber_point_eq (B := B) q
  let Uq : TopologicalSpace.OpenNhdsOf q.1.1 := Eq.ndrec U hq.symm
  have hUq : IsSuitableForUniversalCover Uq := by
    -- Reuse the same suitable neighborhood at the endpoint of the chosen fiber point.
    exact isSuitable_ndrec (B := B) hq U hU
  have hopen_center :
      IsOpen (centerSheet (B := B) q U) := by
    -- After one explicit transport, the centered sheet is an ordinary suitable basic set.
    simpa [centerSheet, Uq] using
      isOpen_basicSet (B := B) q.1 Uq hUq
  have hopen_trace :
      IsOpen {x : projectionMap (B := B) b0 ⁻¹' ({b} : Set B) |
        x.1 ∈ centerSheet (B := B) q U} := by
    -- The fiber trace of an open centered sheet is open by continuity of the subtype inclusion.
    simpa only [Set.preimage] using!
      hopen_center.preimage
        (continuous_subtype_val :
          Continuous fun x :
            projectionMap (B := B) b0 ⁻¹' ({b} : Set B) ↦ x.1)
  have hsingleton :
      {x : projectionMap (B := B) b0 ⁻¹' ({b} : Set B) |
          x.1 ∈ centerSheet (B := B) q U} = {q} := by
    -- In the fiber, the centered sheet meets the fiber only at its center.
    simpa [centerSheet, Uq] using
      (fiber_singleton_eq_sheet_inter (B := B) (b0 := b0)
        (q := q.1) Uq hUq hq)
  simpa [hsingleton] using hopen_trace

/-- The initial segment `γ|[0,t]`, recast so that its source is the
distinguished basepoint `b0`. -/
private abbrev initialSubpath
    {b0 x : B} (γ : Path b0 x) (t : I) : Path b0 (γ t) :=
  (γ.subpath 0 t).cast γ.source.symm rfl

/-- If the short suffix of `γ` from `s` to `t` stays in `U`, then the
canonical endpoint-fixed class at time `t` lies in the basic sheet centered at time `s`. -/
private theorem subpath_mem_basicSet_of_segment_subset
    {b0 x : B} (γ : Path b0 x) (s t : I) (U : TopologicalSpace.OpenNhdsOf (γ s))
    (hseg : ∀ u : I, γ.subpath s t u ∈ (U : Set B)) :
    (⟨γ t, Path.Homotopic.Quotient.mk
        (initialSubpath γ t)⟩ :
      universalCoverCandidate (B := B) b0) ∈
        basicSet
          (⟨γ s, Path.Homotopic.Quotient.mk
              (initialSubpath γ s)⟩ :
            universalCoverCandidate (B := B) b0) U := by
  let y : U := ⟨γ t, by simpa using hseg 1⟩
  have hc_cont : Continuous fun u : I ↦ (⟨γ.subpath s t u, hseg u⟩ : U) := by
    fun_prop
  have hc_source :
      (⟨γ.subpath s t 0, hseg 0⟩ : U) = ⟨γ s, U.mem⟩ := by
    apply Subtype.ext
    simp
  have hc_target :
      (⟨γ.subpath s t 1, hseg 1⟩ : U) = y := by
    apply Subtype.ext
    simp [y]
  let cMap : C(I, U) := ⟨fun u ↦ ⟨γ.subpath s t u, hseg u⟩, hc_cont⟩
  let c : Path ⟨γ s, U.mem⟩ y := ⟨cMap, hc_source, hc_target⟩
  have hc_map :
      c.map continuous_subtype_val = γ.subpath s t := by
    ext u
    rfl
  have hc_quot :
      ((Path.Homotopic.Quotient.mk c).map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(U, B))) =
        Path.Homotopic.Quotient.mk (γ.subpath s t) := by
    simpa only [mk_map] using! congrArg Path.Homotopic.Quotient.mk hc_map
  have hquot :
      (Path.Homotopic.Quotient.mk (initialSubpath γ s)).trans
          ((Path.Homotopic.Quotient.mk c).map
            (⟨Subtype.val, continuous_subtype_val⟩ : C(U, B))) =
        Path.Homotopic.Quotient.mk (initialSubpath γ t) := by
    -- Concatenating the initial segment with the short suffix is homotopic to the direct subpath.
    calc
      (Path.Homotopic.Quotient.mk (initialSubpath γ s)).trans
          ((Path.Homotopic.Quotient.mk c).map
            (⟨Subtype.val, continuous_subtype_val⟩ : C(U, B))) =
        (Path.Homotopic.Quotient.mk (initialSubpath γ s)).trans
          (Path.Homotopic.Quotient.mk (γ.subpath s t)) := by
            rw [hc_quot]
      _ = Path.Homotopic.Quotient.mk
            (((γ.subpath 0 s).trans (γ.subpath s t)).cast γ.source.symm rfl) := by
            rw [← Path.Homotopic.Quotient.mk_trans]
            simp [initialSubpath, Path.cast_trans]
      _ = Path.Homotopic.Quotient.mk (initialSubpath γ t) := by
            exact Path.Homotopic.Quotient.eq.mpr
              ⟨(Path.Homotopy.subpathTransSubpath γ 0 s t).pathCast γ.source.symm rfl⟩
  refine ⟨y, c, ?_⟩
  apply Sigma.ext
  · rfl
  · simpa [c] using hquot.symm

/-- Near any time `t₀`, one can choose an open neighborhood in the unit interval on which
every short suffix of `γ` remains inside the chosen neighborhood of `γ t₀`. -/
private theorem subpath_local_sheet_control
    {b0 x : B} (γ : Path b0 x) (t₀ : I) (U : TopologicalSpace.OpenNhdsOf (γ t₀)) :
    ∃ W : Set I, IsOpen W ∧ t₀ ∈ W ∧
      ∀ ⦃t : I⦄, t ∈ W → ∀ u : I, γ.subpath t₀ t u ∈ (U : Set B) := by
  let F : I × I → B := fun z ↦ γ.subpath t₀ z.1 z.2
  have hF_cont : Continuous F := by
    have hcoord : Continuous fun z : I × I ↦ (t₀, z.1, z.2) := by
      fun_prop
    simpa only [F, Function.comp_apply] using! γ.subpath_continuous_family.comp hcoord
  let N : Set (I × I) := F ⁻¹' (U : Set B)
  have hN_open : IsOpen N := U.isOpen.preimage hF_cont
  have hbase : ({t₀} : Set I) ×ˢ (Set.univ : Set I) ⊆ N := by
    intro z hz
    rcases z with ⟨t, u⟩
    rcases hz with ⟨ht, _⟩
    rcases ht with rfl
    change F (t, u) ∈ (U : Set B)
    simpa [F, Path.subpath_self] using U.mem
  rcases generalized_tube_lemma isCompact_singleton isCompact_univ hN_open hbase with
    ⟨W, V, hW_open, _hV_open, hW_mem, hV_mem, hWV⟩
  refine ⟨W, hW_open, hW_mem (by simp), ?_⟩
  intro t ht u
  have hu : u ∈ V := hV_mem (by simp)
  have hzu : (t, u) ∈ W ×ˢ V := ⟨ht, hu⟩
  show F (t, u) ∈ (U : Set B)
  exact hWV hzu

/-- The canonical family `t ↦ [γ|[0,t]]` is continuous for the
generated path-class topology. -/
private theorem continuous_subpath_family
    [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B]
    {b0 x : B} (γ : Path b0 x) :
    Continuous fun t ↦
      (⟨γ t, Path.Homotopic.Quotient.mk
          (initialSubpath γ t)⟩ :
        universalCoverCandidate (B := B) b0) := by
  let hBasis := isTopologicalBasis_basicSets (B := B) b0
  rw [continuous_def]
  intro N hN
  rw [isOpen_iff_mem_nhds]
  intro t₀ ht₀
  let r₀ : universalCoverCandidate (B := B) b0 :=
    ⟨γ t₀, Path.Homotopic.Quotient.mk
      (initialSubpath γ t₀)⟩
  rcases (hBasis.isOpen_iff.mp hN) r₀ ht₀ with
    ⟨s, hs, hr₀s, hsN⟩
  rcases hs with ⟨q, U, -, rfl⟩
  let U₀ : TopologicalSpace.OpenNhdsOf (γ t₀) :=
    ⟨U.1, endpoint_mem_of_mem_basicSet q U hr₀s⟩
  rcases exists_suitable_neighborhood_subset (B := B) (γ t₀) U₀ with
    ⟨V, hVU, hV⟩
  have hsubset :
      basicSet r₀ V ⊆
        basicSet q U := by
    -- Recenter the basic sheet at the actual value of the canonical family.
    exact
      basicSet_subset_of_mem (B := B) (q := q) (r := r₀) U hr₀s hVU
  rcases subpath_local_sheet_control (B := B) γ t₀ V with
    ⟨W, hW_open, ht₀W, hWmem⟩
  refine mem_nhds_iff.mpr ⟨W, ?_, hW_open, ht₀W⟩
  intro t ht
  have hBasic :
      (⟨γ t, Path.Homotopic.Quotient.mk
          (initialSubpath γ t)⟩ :
        universalCoverCandidate (B := B) b0) ∈
          basicSet r₀ V := by
    -- Local sheet control converts geometric containment in `V` into basis membership upstairs.
    exact
      subpath_mem_basicSet_of_segment_subset (B := B) γ t₀ t V
        (hWmem ht)
  exact hsN (hsubset hBasic)

/-- The covering lift of a path from the distinguished basepoint ends
at the corresponding endpoint-fixed homotopy class. -/
theorem liftPath_endpoint_eq_pathClass
    [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B]
    {b0 x : B}
    (hp : IsPathConnectedCoveringMap
      (projectionMap (B := B) b0))
    (γ : Path b0 x) :
    hp.isCoveringMap.liftPath γ
        (⟨b0, Path.Homotopic.Quotient.refl b0⟩ :
          universalCoverCandidate (B := B) b0)
        γ.source 1 =
      ⟨x, Path.Homotopic.Quotient.mk γ⟩ := by
  let e₀ : universalCoverCandidate (B := B) b0 :=
    ⟨b0, Path.Homotopic.Quotient.refl b0⟩
  let Γ : C(I, universalCoverCandidate (B := B) b0) :=
    ⟨fun t ↦ ⟨γ t, Path.Homotopic.Quotient.mk
        (initialSubpath γ t)⟩,
      continuous_subpath_family (B := B) γ⟩
  have hγ₀ : γ 0 = (projectionMap (B := B) b0) e₀ := γ.source
  have hΓ :
      Γ = hp.isCoveringMap.liftPath γ e₀ hγ₀ := by
    -- The explicit subpath family is a lift of `γ` from `e₀`, so uniqueness identifies it with
    -- the abstract covering lift.
    refine (hp.isCoveringMap.eq_liftPath_iff' hγ₀).2 ?_
    constructor
    · ext t
      rfl
    · apply Sigma.ext
      · exact hγ₀
      · change HEq (Path.Homotopic.Quotient.mk (initialSubpath γ 0))
          (Path.Homotopic.Quotient.mk (Path.refl b0))
        apply Path.Homotopic.hpath_hext
        intro t
        change (γ.subpath 0 0) t = (Path.refl b0) t
        simp only [Path.subpath_self, Path.refl_apply, γ.source]
  have hΓ_one :
      Γ 1 = (⟨x, Path.Homotopic.Quotient.mk γ⟩ :
        universalCoverCandidate (B := B) b0) := by
    -- Evaluating the explicit family at `1` recovers the full path class.
    apply Sigma.ext
    · exact γ.target
    · change HEq (Path.Homotopic.Quotient.mk (initialSubpath γ 1))
        (Path.Homotopic.Quotient.mk γ)
      apply Path.Homotopic.hpath_hext
      intro t
      change (γ.subpath 0 1) t = γ t
      simp only [Path.subpath_zero_one, Path.cast_coe]
  calc
    hp.isCoveringMap.liftPath γ e₀ hγ₀ 1 = Γ 1 := by
      simpa using congrArg (fun f : C(I, universalCoverCandidate (B := B) b0) ↦ f 1) hΓ.symm
    _ = ⟨x, Path.Homotopic.Quotient.mk γ⟩ := hΓ_one

/-- The distinguished point in the path-class model has trivial induced
subgroup in the base fundamental group. -/
private theorem fundamentalGroup_range_eq_bot
    [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B]
    {b0 : B}
    (hp : IsPathConnectedCoveringMap
      (projectionMap (B := B) b0)) :
    (FundamentalGroup.map (projectionMap (B := B) b0)
      (⟨b0, Path.Homotopic.Quotient.refl b0⟩ :
        universalCoverCandidate (B := B) b0)).range = ⊥ := by
  let E : Type u := universalCoverCandidate (B := B) b0
  let p : C(E, B) := projectionMap (B := B) b0
  let e₀ : E := ⟨b0, Path.Homotopic.Quotient.refl b0⟩
  rw [FundamentalGroup.mapOfEq_rfl (f := p) e₀]
  rw [MonoidHom.range_eq_bot_iff]
  apply MonoidHom.ext
  intro γ
  obtain ⟨δ, hδ⟩ := Path.Homotopic.Quotient.mk_surjective γ.toPath
  have hγ : γ = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ) :=
    congrArg (fun q : Path.Homotopic.Quotient e₀ e₀ ↦ FundamentalGroup.fromPath q) hδ.symm
  rw [hγ]
  change FundamentalGroup.mapOfEq p rfl
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)) = 1
  rw [FundamentalGroup.mapOfEq_apply]
  change FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk ((δ.map p.continuous).cast rfl rfl)) = 1
  have hLift :
      δ.toContinuousMap =
        hp.isCoveringMap.liftPath (δ.map p.continuous) e₀ (δ.map p.continuous).source := by
    -- A loop in the total space is already the unique lift of its projection starting at `e₀`.
    refine (hp.isCoveringMap.eq_liftPath_iff' (δ.map p.continuous).source).2 ?_
    constructor
    · rfl
    · exact δ.source
  have hend :
      (⟨b0, Path.Homotopic.Quotient.mk (δ.map p.continuous)⟩ : E) = e₀ := by
    -- Closing up the lifted loop forces the projected path class to be the endpoint formula.
    calc
      (⟨b0, Path.Homotopic.Quotient.mk (δ.map p.continuous)⟩ : E) =
          hp.isCoveringMap.liftPath (δ.map p.continuous) e₀
            (δ.map p.continuous).source 1 := by
              symm
              simpa only [p, e₀, projectionMap_apply] using!
                liftPath_endpoint_eq_pathClass
                  (B := B) (b0 := b0) hp (δ.map p.continuous)
      _ = δ 1 := by
            simpa using congrArg (fun f : C(I, E) ↦ f 1) hLift.symm
      _ = e₀ := δ.target
  have hclass :
      Path.Homotopic.Quotient.mk ((δ.map p.continuous).cast rfl rfl) =
        Path.Homotopic.Quotient.refl b0 := by
    -- Equality of the sigma points identifies the projected loop with the constant loop class.
    exact eq_of_heq (Sigma.mk.inj_iff.mp hend).2
  exact (congrArg (FundamentalGroup.fromPath (x := b0)) hclass).trans
    (FundamentalGroup.one_def (X := B) (x := b0)).symm

/-- The endpoint projection from the based path-class space is a path-connected covering.
Its total space is path connected, and the induced fundamental-group image at the constant
path class is trivial. -/
private theorem projectionMap_covering_certificate
    [ConnectedSpace B] [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B]
    (b0 : B) :
    PathConnectedSpace (universalCoverCandidate b0) ∧
      IsPathConnectedCoveringMap (projectionMap b0) ∧
      (FundamentalGroup.map (projectionMap b0) ⟨b0, Path.Homotopic.Quotient.refl b0⟩).range = ⊥ := by
  let E : Type u := universalCoverCandidate (B := B) b0
  let p : C(E, B) := projectionMap (B := B) b0
  let e₀ : E := ⟨b0, Path.Homotopic.Quotient.refl b0⟩
  have hsurj : Function.Surjective p := surjective_projectionMap
    (B := B) b0
  have hfiber_discrete :
      ∀ b : B, DiscreteTopology (p ⁻¹' ({b} : Set B)) := fun b ↦
        instDiscreteTopologyFiber (B := B) (b0 := b0) (b := b)
  have hcenter_cover :
      ∀ b : B, ∀ U : TopologicalSpace.OpenNhdsOf b, IsSuitableForUniversalCover U →
        ∀ {r : E}, r.1 ∈ (U : Set B) →
          ∃ q : p ⁻¹' ({b} : Set B), r ∈ centerSheet (B := B) q U := by
    intro b U hU r hr
    simpa [p, E] using centerSheet_cover
      (B := B) (b0 := b0) U hU hr
  have hcenter_disjoint :
      ∀ b : B, ∀ U : TopologicalSpace.OpenNhdsOf b, IsSuitableForUniversalCover U →
        Pairwise (fun q₁ q₂ : p ⁻¹' ({b} : Set B) ↦
          Disjoint (centerSheet (B := B) q₁ U)
            (centerSheet (B := B) q₂ U)) := by
    intro b U hU
    simpa [p, E] using centerSheets_pairwise_disjoint
      (B := B) (b0 := b0) U hU
  have hsheet_inj :
      ∀ b : B, ∀ U : TopologicalSpace.OpenNhdsOf b, IsSuitableForUniversalCover U →
        ∀ q : p ⁻¹' ({b} : Set B),
          (centerSheet (B := B) q U).InjOn p := by
    intro b U hU q
    simpa [p, E] using injOn_centerSheet
      (B := B) (b0 := b0) U hU q
  have hopenMap : IsOpenMap p := by
    simpa [p, E] using isOpenMap_projectionMap (B := B) b0
  have hp : IsPathConnectedCoveringMap p := by
    refine ⟨hsurj, fun b ↦ ?_⟩
    rcases exists_suitable_neighborhood (B := B) b with ⟨U, hU⟩
    have hfiber_nonempty : Nonempty (p ⁻¹' ({b} : Set B)) := by
      rcases hsurj b with ⟨e, he⟩
      exact ⟨⟨e, by simpa using he⟩⟩
    have hopen_iff :
        ∀ q : p ⁻¹' ({b} : Set B), ∀ {W : Set B}, W ⊆ (U : Set B) →
          (IsOpen W ↔ IsOpen (p ⁻¹' W ∩ centerSheet (B := B) q U)) := by
      intro q W hWU
      constructor
      · intro hW
        -- Open subsets downstairs pull back to open traces on each centered sheet.
        exact (hW.preimage p.continuous).inter
          (isOpen_centerSheet (B := B) (b0 := b0) U hU q)
      · intro hPre
        have himage :
            p '' (p ⁻¹' W ∩ centerSheet (B := B) q U) = W := by
          ext y
          constructor
          · rintro ⟨x, hx, rfl⟩
            exact hx.1
          · intro hy
            have hyU : y ∈ (U : Set B) := hWU hy
            have hsurjOn :=
              surjOn_centerSheet (B := B) (b0 := b0) U hU q
            rcases hsurjOn hyU with
              ⟨x, hxSheet, hpx⟩
            have hxW : x ∈ p ⁻¹' W := by
              show p x ∈ W
              exact hpx ▸ hy
            exact ⟨x, ⟨hxW, hxSheet⟩, hpx⟩
        -- Global openness of `p` converts the image equality into the reverse `open_iff` direction.
        simpa [himage] using hopenMap _ hPre
    let t : Bundle.Trivialization (p ⁻¹' ({b} : Set B)) p :=
      @IsOpen.trivializationDiscrete E B _ _ p
        ⟨fun _ ↦ e₀⟩ (p ⁻¹' ({b} : Set B))
        hfiber_nonempty _ (instDiscreteTopologyFiber (B := B) (b0 := b0) (b := b))
        (fun q ↦ centerSheet (B := B) q U) (U : Set B) U.isOpen hopen_iff
        (hsheet_inj b U hU)
        (fun q ↦ surjOn_centerSheet
          (B := B) (b0 := b0) U hU q)
        (hcenter_disjoint b U hU)
        (by
          intro r hr
          rcases hcenter_cover b U hU hr with ⟨q, hq⟩
          exact Set.mem_iUnion.mpr ⟨q, hq⟩)
    have hbase : (U : Set B) ⊆ t.baseSet := by
      change (U : Set B) ⊆ (U : Set B)
      exact subset_rfl
    refine ⟨hfiber_discrete b, (U : Set B), U.mem, U.isOpen, hU.1, ?_, ?_, ?_⟩
    · -- The preimage of the suitable neighborhood is open by continuity of the endpoint map.
      simpa using U.isOpen.preimage p.continuous
    · -- The centered sheets package into the required product chart via `trivializationDiscrete`.
      exact t.preimageHomeomorph hbase
    · intro e
      -- The product chart records the basepoint coordinate as the projection of `e`.
      have hApply := t.preimageHomeomorph_apply hbase e
      exact congrArg (fun z ↦ z.1.1) hApply
  have hjoined_from_base : ∀ e : E, Joined e₀ e := by
    intro e
    rcases e with ⟨x, q⟩
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
    let Γ : Path e₀ (⟨x, Path.Homotopic.Quotient.mk γ⟩ : E) :=
      Path.mk (hp.isCoveringMap.liftPath γ e₀ γ.source)
        (hp.isCoveringMap.liftPath_zero γ e₀ γ.source)
        (liftPath_endpoint_eq_pathClass (B := B) (b0 := b0) hp γ)
    -- The explicit lifted path joins the distinguished basepoint to the chosen endpoint class.
    exact ⟨Γ⟩
  have hEpath : PathConnectedSpace E := by
    refine ⟨⟨e₀⟩, ?_⟩
    intro x y
    -- Join any two points by returning to `e₀` and then following the canonical lift outward.
    exact (hjoined_from_base x).symm.trans (hjoined_from_base y)
  have hbot :
      (FundamentalGroup.map p e₀).range = ⊥ := by
    -- A loop at `e₀` projects to the trivial class because its covering lift closes up at `e₀`.
    change
      (FundamentalGroup.map
        (projectionMap (B := B) b0)
        (⟨b0, Path.Homotopic.Quotient.refl b0⟩ : universalCoverCandidate (B := B) b0)).range =
        ⊥
    exact fundamentalGroup_range_eq_bot
      (B := B) (b0 := b0) hp
  exact ⟨hEpath, hp, hbot⟩

/-- For a chosen basepoint in a connected, locally path-connected, semilocally simply connected
space, the endpoint projection from the space of based path classes is a universal covering. -/
theorem isUniversalCoveringMap_projectionMap
    [ConnectedSpace B] [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B]
    (b0 : B) : IsUniversalCoveringMap (projectionMap b0) := by
  obtain ⟨hpath, hp, hbot⟩ := projectionMap_covering_certificate b0
  exact @IsPathConnectedCoveringMap.isUniversalCoveringMap_of_range_eq_bot
    B _ (universalCoverCandidate b0) _ hpath (projectionMap b0) hp _ hbot

/-- A connected, locally path-connected, semilocally simply connected space admits a
path-connected covering with path-connected total space and trivial induced fundamental-group
image at a point. -/
theorem exists_covering_range_eq_bot
    [ConnectedSpace B] [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B] :
    ∃ (E : Type u) (_ : TopologicalSpace E) (_ : PathConnectedSpace E) (p : C(E, B)),
      IsPathConnectedCoveringMap p ∧ ∃ e : E, (FundamentalGroup.map p e).range = ⊥ := by
  obtain ⟨b0⟩ := (inferInstance : Nonempty B)
  obtain ⟨hpath, hp, hbot⟩ := projectionMap_covering_certificate b0
  exact ⟨universalCoverCandidate b0, inferInstance, hpath, projectionMap b0, hp,
    ⟨b0, Path.Homotopic.Quotient.refl b0⟩, hbot⟩

end UniversalCover

/-- A connected, locally path-connected, semilocally simply connected space admits a universal
covering map, given by the endpoint projection from the space of based path classes. -/
theorem exists_universalCoveringMap [ConnectedSpace B] [LocallyPathConnectedSpace B]
    [SemilocallySimplyConnectedSpace B] :
    ∃ X : Over (TopCat.of B), IsUniversalCoveringMap X.hom := by
  obtain ⟨b0⟩ := (inferInstance : Nonempty B)
  exact ⟨Over.mk (TopCat.ofHom (UniversalCover.projectionMap b0)),
    UniversalCover.isUniversalCoveringMap_projectionMap b0⟩
