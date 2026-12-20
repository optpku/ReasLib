/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Homotopy.LocallyContractible
public import Mathlib.Topology.Sets.Opens
public import ReasLib.AlgebraicTopology.FundamentalGroup

/-!
# Semilocally simply connected spaces

A space is semilocally simply connected if each point has an open
neighborhood whose loops based at that point become null-homotopic in the
ambient space. `SemilocallySimplyConnectedSpace` expresses this by requiring
the inclusion to induce the trivial homomorphism on fundamental groups.

A null-homotopic map induces the trivial homomorphism on fundamental groups,
which gives the result for locally contractible spaces. The module also
provides instances for strongly locally contractible spaces and simply
connected spaces.

## References

* J. Peter May, *A Concise Course in Algebraic Topology* (1999), Section 3.8.
-/

@[expose] public section

open FundamentalGroup
open Path.Homotopic.Quotient
open TopologicalSpace.OpenNhdsOf
open CategoryTheory FundamentalGroupoidFunctor
open ContinuousMap

universe u

/-- A topological space is semilocally simply connected when each point has an open
neighborhood whose inclusion induces the trivial map on its based fundamental group. -/
class SemilocallySimplyConnectedSpace (B : Type u) [TopologicalSpace B] : Prop where
  /-- Each point admits an open neighborhood whose inclusion induces the trivial map on its
  based fundamental group. -/
  trivial_fundamentalGroup_map (b : B) :
    ∃ U : TopologicalSpace.OpenNhdsOf b,
      FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, B)) ⟨b, U.mem⟩ = 1

variable {B : Type u} [TopologicalSpace B]

/-- A null-homotopic map induces the trivial morphism on based fundamental groups. -/
theorem ContinuousMap.Nullhomotopic.fundamentalGroup_map_eq_one
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, Y)} (hf : f.Nullhomotopic) (x : X) :
    FundamentalGroup.map f x = 1 := by
  obtain ⟨y, H⟩ := hf
  let η : FundamentalGroupoid.map f ⟶ FundamentalGroupoid.map (ContinuousMap.const X y) :=
    homotopicMapsNatIso H.some
  ext p
  change (FundamentalGroupoid.map f).map p.toArrow = 𝟙 (FundamentalGroupoid.mk (f x))
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective p.toPath
  let q : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk x :=
    Path.Homotopic.Quotient.mk γ
  rw [show p.toArrow = q from hγ.symm]
  let e : FundamentalGroupoid.mk (f x) ≅ FundamentalGroupoid.mk y :=
    (Groupoid.isoEquivHom (C := FundamentalGroupoid Y) _ _).symm
      (η.app (FundamentalGroupoid.mk x))
  have hη := η.naturality q
  have hconst :
      (FundamentalGroupoid.map (ContinuousMap.const X y)).map q =
        𝟙 (FundamentalGroupoid.mk y) := by
    change ⟦γ.map (ContinuousMap.const X y).continuous⟧ = ⟦Path.refl y⟧
    rfl
  have hη' : (FundamentalGroupoid.map f).map q ≫ e.hom = e.hom := by
    have hcomp := congrArg
      (fun k : FundamentalGroupoid.mk y ⟶ FundamentalGroupoid.mk y ↦ e.hom ≫ k) hconst
    exact Eq.trans hη (Eq.trans hcomp (CategoryTheory.Category.comp_id e.hom))
  exact (e.eq_comp_inv.mpr hη').trans e.hom_inv_id

/-- Locally contractible spaces are semilocally simply connected. -/
theorem LocallyContractibleSpace.semilocallySimplyConnectedSpace
    (hB : LocallyContractibleSpace B) : SemilocallySimplyConnectedSpace B := by
  refine ⟨fun b ↦ ?_⟩
  obtain ⟨V, hVuniv, hVmem, hnull⟩ := hB b Set.univ (by simp)
  obtain ⟨U, -, hUV⟩ := basis_nhds.mem_iff.mp hVmem
  let i : C(U, B) := ⟨Subtype.val, continuous_subtype_val⟩
  have hi :
      i =
        (⟨Subtype.val, continuous_subtype_val⟩ : C(Set.univ, B)).comp
          ((ContinuousMap.inclusion hVuniv).comp (ContinuousMap.inclusion hUV)) := by
    ext x
    rfl
  have hnull' : i.Nullhomotopic := by
    rw [hi]
    exact (hnull.comp_left (ContinuousMap.inclusion hUV)).comp_right
      (⟨Subtype.val, continuous_subtype_val⟩ : C(Set.univ, B))
  exact ⟨U, hnull'.fundamentalGroup_map_eq_one ⟨b, U.mem⟩⟩

/-- Strongly locally contractible spaces are semilocally simply connected. -/
instance instSemilocallySimplyConnectedSpaceOfStronglyLocallyContractibleSpace
    [StronglyLocallyContractibleSpace B] : SemilocallySimplyConnectedSpace B :=
  LocallyContractibleSpace.semilocallySimplyConnectedSpace
    StronglyLocallyContractibleSpace.locallyContractible

/-- A simply connected space is semilocally simply connected. -/
instance instSemilocallySimplyConnectedSpaceOfSimplyConnectedSpace
    [SimplyConnectedSpace B] : SemilocallySimplyConnectedSpace B where
  trivial_fundamentalGroup_map b := by
    refine ⟨⊤, ?_⟩
    exact MonoidHom.ext fun _ ↦ Subsingleton.elim _ _
