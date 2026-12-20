/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicTopology.FundamentalGroup.OpenCover
import ReasLib.Topology.Homotopy.FiniteCover
public import Mathlib.CategoryTheory.Limits.IsLimit

/-!
# Fundamental groups of finite unions in an open cover

Let `O` be an open cover closed under nonempty finite intersections, and let `x`
lie in every member. A finite stage is a nonempty finite subcollection closed
under nonempty finite intersections. `finiteStageDiagram` assigns to each stage
the fundamental group of its union at `x`, with maps induced by inclusions.
`finiteStageIsColimit` identifies the ambient fundamental group `π₁(X, x)` as
the colimit of this diagram via the maps induced by inclusion into `X`.

Compactness places each loop and each homotopy of loops in a finite stage
union. Common refinements let a compatible family of homomorphisms on the
stages assign a value to each loop class independently of the stage and the
representative.
-/

public section

universe u v

open CategoryTheory CategoryTheory.Limits TopologicalSpace.Opens unitInterval
open TopologicalSpace.IsOpenCover (FiniteIntersectionStage ClosedUnderNonemptyFiniteIntersections)
open scoped FundamentalGroupoid

noncomputable section

variable {ι : Type v} {X : Type u} [TopologicalSpace X]

namespace FundamentalGroup

/-- The diagram sending a finite intersection-closed subcollection `S` to the group `π₁(U_S, x)`.
-/
abbrev finiteStageDiagram
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (x : X) (hx : ∀ i, x ∈ O i) :
    FiniteIntersectionStage O ⥤ GrpCat :=
  FiniteIntersectionStage.toUnionIndex O ⋙
    FundamentalGroup.openCoverDiagram
      (FiniteIntersectionStage.union O) x
      (FiniteIntersectionStage.mem_union_of_forall O x hx)

/-- The canonical cocone from the groups `π₁(U_S, x)` to the ambient fundamental group
`π₁(X, x)`. -/
abbrev finiteStageCocone
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (x : X) (hx : ∀ i, x ∈ O i) :
    Cocone (finiteStageDiagram O x hx) :=
  (FundamentalGroup.openCoverCocone
      (FiniteIntersectionStage.union O) x
      (FiniteIntersectionStage.mem_union_of_forall O x hx)).whisker
    (FiniteIntersectionStage.toUnionIndex O)

/-- For a cover closed under nonempty finite intersections, every loop has image in some finite
stage union `U_S`. -/
private theorem loop_image_subset_finite_intersection_closed_union
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : ClosedUnderNonemptyFiniteIntersections O)
    {x : X} (γ : Path x x) :
    ∃ S : FiniteIntersectionStage O,
      Set.range γ ⊆ (FiniteIntersectionStage.union O S : Set X) := by
  obtain ⟨S, hS⟩ :=
    TopologicalSpace.IsOpenCover.exists_stage_covering_loop O hO hinter γ
  exact ⟨S, by simpa only [FiniteIntersectionStage.coe_union] using hS⟩

/-- For a cover closed under nonempty finite intersections, every loop homotopy has image in some
finite stage union `U_S`. -/
private theorem homotopy_image_subset_finite_intersection_closed_union
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : ClosedUnderNonemptyFiniteIntersections O)
    {x : X} {γ₀ γ₁ : Path x x} (H : Path.Homotopy γ₀ γ₁) :
    ∃ S : FiniteIntersectionStage O,
      Set.range H ⊆ (FiniteIntersectionStage.union O S : Set X) := by
  obtain ⟨S, hS⟩ :=
    TopologicalSpace.IsOpenCover.exists_stage_covering_homotopy O hO hinter H
  exact ⟨S, by simpa only [FiniteIntersectionStage.coe_union] using hS⟩

/-- The common basepoint of `X` determines the canonical basepoint of a
finite stage `U_S`. -/
private noncomputable abbrev stage_union_basepoint
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (x : X) (hx : ∀ i, x ∈ O i)
    (S : FiniteIntersectionStage O) :
    FiniteIntersectionStage.union O S :=
  ⟨x, FiniteIntersectionStage.mem_union_of_forall O x hx S⟩

/-- Enlarging a finite stage preserves the chosen common basepoint. -/
private theorem stage_union_inclusion_basepoint
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (x : X) (hx : ∀ i, x ∈ O i)
    {S T : FiniteIntersectionStage O}
    (hST : S ≤ T) :
    (((toTopCat (TopCat.of X)).map
        (homOfLE (FiniteIntersectionStage.union_mono O hST))).hom)
        (stage_union_basepoint O x hx S) =
      stage_union_basepoint O x hx T := by
  -- Both subtype points have ambient coordinate `x`; only the membership proof changes.
  apply Subtype.ext
  rfl

/-- Enlarging a finite stage induces the canonical map on fundamental
groups. -/
private noncomputable abbrev stage_union_inclusion_hom
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (x : X) (hx : ∀ i, x ∈ O i)
    {S T : FiniteIntersectionStage O}
    (hST : S ≤ T) :
    GrpCat.of (FundamentalGroup (FiniteIntersectionStage.union O S) (stage_union_basepoint O x hx S)) ⟶
      GrpCat.of (FundamentalGroup (FiniteIntersectionStage.union O T) (stage_union_basepoint O x hx T)) :=
  GrpCat.ofHom <|
    FundamentalGroup.mapOfEq
      (((toTopCat (TopCat.of X)).map
          (homOfLE (FiniteIntersectionStage.union_mono O hST))).hom)
      (stage_union_inclusion_basepoint O x hx hST)

/-- The inclusion of a stage union into `X` sends the stage basepoint to `x`. -/
private theorem stage_union_to_ambient_basepoint
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (x : X) (hx : ∀ i, x ∈ O i)
    (S : FiniteIntersectionStage O) :
    (inclusion' (FiniteIntersectionStage.union O S)).hom (stage_union_basepoint O x hx S) = x := by
  -- The stage-union inclusion forgets the subtype proof and keeps the ambient point.
  rfl

/-- The inclusion of a finite stage union into `X` gives the canonical
map on fundamental groups. -/
private noncomputable abbrev stage_union_to_ambient_hom
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (x : X) (hx : ∀ i, x ∈ O i)
    (S : FiniteIntersectionStage O) :
    GrpCat.of (FundamentalGroup (FiniteIntersectionStage.union O S) (stage_union_basepoint O x hx S)) ⟶
      GrpCat.of (FundamentalGroup X x) :=
  GrpCat.ofHom <|
    FundamentalGroup.mapOfEq (inclusion' (FiniteIntersectionStage.union O S)).hom
      (stage_union_to_ambient_basepoint O x hx S)

/-- The derived-stage diagram map is definitionally the canonical
fundamental-group map induced by stage enlargement. -/
private theorem finiteStageDiagram_map_eq
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (x : X) (hx : ∀ i, x ∈ O i)
    {S T : FiniteIntersectionStage O}
    (hST : S ⟶ T) :
    (finiteStageDiagram O x hx).map hST =
      stage_union_inclusion_hom O x hx hST.le := by
  rfl

/-- The whiskered ambient cocone leg is definitionally the canonical
stage-union inclusion map on fundamental groups. -/
private theorem finiteStageCocone_app_eq
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (x : X) (hx : ∀ i, x ∈ O i)
    (S : FiniteIntersectionStage O) :
    (finiteStageCocone O x hx).ι.app S =
      stage_union_to_ambient_hom O x hx S := by
  rfl

/-- The literal stage lift of an ambient loop starts at the chosen stage
basepoint. -/
private theorem ambient_loop_in_stage_source
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (x : X) (hx : ∀ i, x ∈ O i)
    (S : FiniteIntersectionStage O)
    (γ : Path x x)
    (hγ : Set.range γ ⊆ (FiniteIntersectionStage.union O S : Set X)) :
    (⟨γ 0, hγ ⟨0, rfl⟩⟩ : FiniteIntersectionStage.union O S) = stage_union_basepoint O x hx S := by
  -- At time `0`, the ambient loop is at `x`, so the lifted stage point is the chosen basepoint.
  apply Subtype.ext
  exact γ.source

/-- The literal stage lift of an ambient loop ends at the chosen stage
basepoint. -/
private theorem ambient_loop_in_stage_target
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (x : X) (hx : ∀ i, x ∈ O i)
    (S : FiniteIntersectionStage O)
    (γ : Path x x)
    (hγ : Set.range γ ⊆ (FiniteIntersectionStage.union O S : Set X)) :
    (⟨γ 1, hγ ⟨1, rfl⟩⟩ : FiniteIntersectionStage.union O S) = stage_union_basepoint O x hx S := by
  -- At time `1`, the ambient loop again returns to `x`.
  apply Subtype.ext
  exact γ.target

/-- An ambient loop whose image lies in a finite stage can be regarded as
a loop in that stage union. -/
private noncomputable def ambient_loop_in_stage
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (x : X) (hx : ∀ i, x ∈ O i)
    (S : FiniteIntersectionStage O)
    (γ : Path x x)
    (hγ : Set.range γ ⊆ (FiniteIntersectionStage.union O S : Set X)) :
    Path (stage_union_basepoint O x hx S) (stage_union_basepoint O x hx S) :=
  { toContinuousMap :=
      { toFun := fun t ↦ ⟨γ t, hγ ⟨t, rfl⟩⟩
        continuous_toFun := Continuous.subtype_mk γ.continuous fun t ↦ hγ ⟨t, rfl⟩ }
    source' := ambient_loop_in_stage_source O x hx S γ hγ
    target' := ambient_loop_in_stage_target O x hx S γ hγ }

/-- After enlarging a finite stage, the lifted ambient loop becomes the
same literal loop in the larger stage. -/
private theorem ambient_loop_in_stage_map_stage_union_inclusion
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (x : X) (hx : ∀ i, x ∈ O i)
    {S T : FiniteIntersectionStage O}
    (hST : S ≤ T)
    (γ : Path x x)
    (hγS : Set.range γ ⊆ (FiniteIntersectionStage.union O S : Set X))
    (hγT : Set.range γ ⊆ (FiniteIntersectionStage.union O T : Set X)) :
    ((ambient_loop_in_stage O x hx S γ hγS).map
          (((toTopCat (TopCat.of X)).map
              (homOfLE (FiniteIntersectionStage.union_mono O hST))).hom.continuous)).cast
        (stage_union_inclusion_basepoint O x hx hST).symm
        (stage_union_inclusion_basepoint O x hx hST).symm =
      ambient_loop_in_stage O x hx T γ hγT := by
  -- Both paths have the same ambient coordinate at every time, so extensionality suffices.
  ext t
  apply Subtype.ext
  rfl

/-- Enlarging a finite stage sends the lifted ambient loop class to the
same ambient loop class viewed in the larger stage. -/
private theorem stage_union_inclusion_hom_apply_ambient_loop
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (x : X) (hx : ∀ i, x ∈ O i)
    {S T : FiniteIntersectionStage O}
    (hST : S ≤ T)
    (γ : Path x x)
    (hγS : Set.range γ ⊆ (FiniteIntersectionStage.union O S : Set X))
    (hγT : Set.range γ ⊆ (FiniteIntersectionStage.union O T : Set X)) :
    (stage_union_inclusion_hom O x hx hST).hom
        (FundamentalGroup.fromPath ⟦ambient_loop_in_stage O x hx S γ hγS⟧) =
      FundamentalGroup.fromPath ⟦ambient_loop_in_stage O x hx T γ hγT⟧ := by
  let f :
      C(FiniteIntersectionStage.union O S, FiniteIntersectionStage.union O T) :=
    ((toTopCat (TopCat.of X)).map
      (homOfLE (FiniteIntersectionStage.union_mono O hST))).hom
  have hraw :=
    FundamentalGroup.mapOfEq_apply
      (f := f)
      (h := stage_union_inclusion_basepoint O x hx hST)
      (p := FundamentalGroup.fromPath ⟦ambient_loop_in_stage O x hx S γ hγS⟧)
  have hnorm :
      FundamentalGroup.fromPath
          ⟦((ambient_loop_in_stage O x hx S γ hγS).map f.continuous).cast
              (stage_union_inclusion_basepoint O x hx hST).symm
              (stage_union_inclusion_basepoint O x hx hST).symm⟧ =
        FundamentalGroup.fromPath ⟦ambient_loop_in_stage O x hx T γ hγT⟧ := by
    -- Normalize the mapped lifted loop to the literal lift in the larger stage.
    exact congrArg FundamentalGroup.fromPath <|
      congrArg Path.Homotopic.Quotient.mk <|
        ambient_loop_in_stage_map_stage_union_inclusion O x hx hST γ hγS hγT
  -- Apply `mapOfEq_apply`, then rewrite the mapped loop into the larger-stage lift.
  exact hraw.trans hnorm

/-- Evaluating one ambient loop in two finite stages gives the same
result after passing to a common refinement. -/
private theorem ambient_stage_value_eq_of_common_refinement
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (x : X) (hx : ∀ i, x ∈ O i)
    (hinter : ClosedUnderNonemptyFiniteIntersections O)
    (C : Cocone (finiteStageDiagram O x hx))
    (γ : Path x x)
    {S T : FiniteIntersectionStage O}
    (hγS : Set.range γ ⊆ (FiniteIntersectionStage.union O S : Set X))
    (hγT : Set.range γ ⊆ (FiniteIntersectionStage.union O T : Set X)) :
    (C.ι.app S).hom (FundamentalGroup.fromPath ⟦ambient_loop_in_stage O x hx S γ hγS⟧) =
      (C.ι.app T).hom (FundamentalGroup.fromPath ⟦ambient_loop_in_stage O x hx T γ hγT⟧) := by
  classical
  have hST_nonempty : (((S : Finset ι) ∪ (T : Finset ι)) : Finset ι).Nonempty := by
    rcases S.2.1 with ⟨i, hi⟩
    exact ⟨i, Finset.mem_union.mpr (Or.inl hi)⟩
  obtain ⟨R, hR⟩ :=
    ClosedUnderNonemptyFiniteIntersections.exists_nonempty_stage O hinter ((S : Finset ι) ∪ (T : Finset ι))
      hST_nonempty
  have hSR : S ≤ R := fun i hi ↦ hR (Finset.mem_union.mpr (Or.inl hi))
  have hTR : T ≤ R := fun i hi ↦ hR (Finset.mem_union.mpr (Or.inr hi))
  have hγR_fromS : Set.range γ ⊆ (FiniteIntersectionStage.union O R : Set X) := by
    -- Enlarging the stage preserves containment of the loop image.
    intro y hy
    exact FiniteIntersectionStage.union_mono O hSR (hγS hy)
  have hγR_fromT : Set.range γ ⊆ (FiniteIntersectionStage.union O R : Set X) := by
    -- The same enlargement argument applies from `T` to `R`.
    intro y hy
    exact FiniteIntersectionStage.union_mono O hTR (hγT hy)
  have hS_to_R :
      (C.ι.app S).hom (FundamentalGroup.fromPath ⟦ambient_loop_in_stage O x hx S γ hγS⟧) =
        (C.ι.app R).hom (FundamentalGroup.fromPath ⟦ambient_loop_in_stage O x hx R γ hγR_fromS⟧) := by
    have hnat :=
      congrArg
        (fun k ↦
          k.hom (FundamentalGroup.fromPath ⟦ambient_loop_in_stage O x hx S γ hγS⟧))
        (C.w (show S ⟶ R from homOfLE hSR))
    calc
      (C.ι.app S).hom (FundamentalGroup.fromPath ⟦ambient_loop_in_stage O x hx S γ hγS⟧) =
        (C.ι.app R).hom
          (((finiteStageDiagram O x hx).map
              (show S ⟶ R from homOfLE hSR)).hom
            (FundamentalGroup.fromPath ⟦ambient_loop_in_stage O x hx S γ hγS⟧)) := by
              exact hnat.symm
      _ = (C.ι.app R).hom (FundamentalGroup.fromPath ⟦ambient_loop_in_stage O x hx R γ hγR_fromS⟧) := by
            rw [finiteStageDiagram_map_eq O x hx]
            exact congrArg (fun z ↦ (C.ι.app R).hom z) <|
              stage_union_inclusion_hom_apply_ambient_loop O x hx hSR γ hγS hγR_fromS
  have hT_to_R :
      (C.ι.app T).hom (FundamentalGroup.fromPath ⟦ambient_loop_in_stage O x hx T γ hγT⟧) =
        (C.ι.app R).hom (FundamentalGroup.fromPath ⟦ambient_loop_in_stage O x hx R γ hγR_fromT⟧) := by
    have hnat :=
      congrArg
        (fun k ↦
          k.hom (FundamentalGroup.fromPath ⟦ambient_loop_in_stage O x hx T γ hγT⟧))
        (C.w (show T ⟶ R from homOfLE hTR))
    calc
      (C.ι.app T).hom (FundamentalGroup.fromPath ⟦ambient_loop_in_stage O x hx T γ hγT⟧) =
        (C.ι.app R).hom
          (((finiteStageDiagram O x hx).map
              (show T ⟶ R from homOfLE hTR)).hom
            (FundamentalGroup.fromPath ⟦ambient_loop_in_stage O x hx T γ hγT⟧)) := by
              exact hnat.symm
      _ = (C.ι.app R).hom (FundamentalGroup.fromPath ⟦ambient_loop_in_stage O x hx R γ hγR_fromT⟧) := by
            rw [finiteStageDiagram_map_eq O x hx]
            exact congrArg (fun z ↦ (C.ι.app R).hom z) <|
              stage_union_inclusion_hom_apply_ambient_loop O x hx hTR γ hγT hγR_fromT
  -- Both stage evaluations agree with the common-refinement evaluation.
  exact hS_to_R.trans hT_to_R.symm

/-- If a loop homotopy stays inside one finite stage, then the source
loop already stays inside that stage. -/
private theorem path_range_subset_of_homotopy_source
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (S : FiniteIntersectionStage O)
    {x : X} {γ₀ γ₁ : Path x x} (H : Path.Homotopy γ₀ γ₁)
    (hH : Set.range H ⊆ (FiniteIntersectionStage.union O S : Set X)) :
    Set.range γ₀ ⊆ (FiniteIntersectionStage.union O S : Set X) := by
  -- Evaluate the homotopy on the left edge to recover the source loop.
  intro y hy
  rcases hy with ⟨t, rfl⟩
  exact hH ⟨(0, t), H.map_zero_left t⟩

/-- If a loop homotopy stays inside one finite stage, then the target
loop already stays inside that stage. -/
private theorem path_range_subset_of_homotopy_target
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (S : FiniteIntersectionStage O)
    {x : X} {γ₀ γ₁ : Path x x} (H : Path.Homotopy γ₀ γ₁)
    (hH : Set.range H ⊆ (FiniteIntersectionStage.union O S : Set X)) :
    Set.range γ₁ ⊆ (FiniteIntersectionStage.union O S : Set X) := by
  -- Evaluate the homotopy on the right edge to recover the target loop.
  intro y hy
  rcases hy with ⟨t, rfl⟩
  exact hH ⟨(1, t), H.map_one_left t⟩

/-- If two loops both stay inside one finite stage, then their
concatenation stays inside that stage as well. -/
private theorem path_trans_range_subset
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (S : FiniteIntersectionStage O)
    {x : X} {γ δ : Path x x}
    (hδ : Set.range δ ⊆ (FiniteIntersectionStage.union O S : Set X))
    (hγ : Set.range γ ⊆ (FiniteIntersectionStage.union O S : Set X)) :
    Set.range (δ.trans γ) ⊆ (FiniteIntersectionStage.union O S : Set X) := by
  -- Split the concatenated path at time `1/2` and use the corresponding factor.
  intro y hy
  rcases hy with ⟨t, rfl⟩
  rw [Path.trans_apply]
  split_ifs with ht
  · exact hδ ⟨⟨2 * t, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, ht⟩⟩, rfl⟩
  · exact hγ
      ⟨⟨2 * t - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 ht).le, t.2.2⟩⟩, rfl⟩

/-- A loop homotopy that stays in one finite stage yields homotopic
stage lifts of its endpoints. -/
private theorem ambient_loop_in_stage_homotopic
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (x : X) (hx : ∀ i, x ∈ O i)
    (S : FiniteIntersectionStage O)
    {γ₀ γ₁ : Path x x} (H : Path.Homotopy γ₀ γ₁)
    (hH : Set.range H ⊆ (FiniteIntersectionStage.union O S : Set X)) :
    (ambient_loop_in_stage O x hx S γ₀
        (path_range_subset_of_homotopy_source O S H hH)).Homotopic
      (ambient_loop_in_stage O x hx S γ₁
        (path_range_subset_of_homotopy_target O S H hH)) := by
  -- Lift the ambient homotopy pointwise into the stage subtype.
  refine ⟨
    { toContinuousMap :=
        { toFun := fun p ↦ ⟨H p, hH ⟨p, rfl⟩⟩
          continuous_toFun := Continuous.subtype_mk H.continuous fun p ↦ hH ⟨p, rfl⟩ }
      map_zero_left := ?_
      map_one_left := ?_
      prop' := ?_ }⟩
  · intro t
    -- On the left edge we recover the lifted source loop.
    apply Subtype.ext
    exact H.map_zero_left t
  · intro t
    -- On the right edge we recover the lifted target loop.
    apply Subtype.ext
    exact H.map_one_left t
  · intro t y hy
    -- Along the top and bottom edges the homotopy stays at the common basepoint.
    apply Subtype.ext
    exact H.prop t y hy

/-- Lifting an ambient concatenation into one finite stage agrees with
concatenating the two lifted stage loops. -/
private theorem ambient_loop_in_stage_trans
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (x : X) (hx : ∀ i, x ∈ O i)
    (S : FiniteIntersectionStage O)
    (γ δ : Path x x)
    (hγ : Set.range γ ⊆ (FiniteIntersectionStage.union O S : Set X))
    (hδ : Set.range δ ⊆ (FiniteIntersectionStage.union O S : Set X)) :
    ambient_loop_in_stage O x hx S (δ.trans γ) (path_trans_range_subset O S hδ hγ) =
      (ambient_loop_in_stage O x hx S δ hδ).trans
        (ambient_loop_in_stage O x hx S γ hγ) := by
  -- Both paths have the same ambient coordinate at every time after expanding concatenation.
  ext t
  change
    (δ.trans γ) t =
      (((ambient_loop_in_stage O x hx S δ hδ).trans
          (ambient_loop_in_stage O x hx S γ hγ)) t).1
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs <;> rfl

/-- Once two ambient loops already live in one finite stage, the cocone
value of their product is computed inside that single stage. -/
private theorem ambient_stage_value_mul_of_common_stage
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (x : X) (hx : ∀ i, x ∈ O i)
    (C : Cocone (finiteStageDiagram O x hx))
    (S : FiniteIntersectionStage O)
    (γ δ : Path x x)
    (hγ : Set.range γ ⊆ (FiniteIntersectionStage.union O S : Set X))
    (hδ : Set.range δ ⊆ (FiniteIntersectionStage.union O S : Set X)) :
    (C.ι.app S).hom
        (FundamentalGroup.fromPath
          ⟦ambient_loop_in_stage O x hx S (δ.trans γ) (path_trans_range_subset O S hδ hγ)⟧) =
      ((C.ι.app S).hom
          (FundamentalGroup.fromPath ⟦ambient_loop_in_stage O x hx S γ hγ⟧)) *
        ((C.ι.app S).hom
          (FundamentalGroup.fromPath ⟦ambient_loop_in_stage O x hx S δ hδ⟧)) := by
  have hloop :
      FundamentalGroup.fromPath
          ⟦ambient_loop_in_stage O x hx S (δ.trans γ) (path_trans_range_subset O S hδ hγ)⟧ =
        FundamentalGroup.fromPath ⟦ambient_loop_in_stage O x hx S γ hγ⟧ *
          FundamentalGroup.fromPath ⟦ambient_loop_in_stage O x hx S δ hδ⟧ := by
    -- Normalize the lifted concatenation to the product in the stage fundamental group.
    rw [FundamentalGroup.mul_def, ambient_loop_in_stage_trans O x hx S γ δ hγ hδ]
    rfl
  -- After rewriting the source loop class, multiplicativity of the cocone leg finishes.
  exact (congrArg (fun q ↦ (C.ι.app S).hom q) hloop).trans (MonoidHom.map_mul _ _ _)

/-- The ambient image of a loop in a finite stage still lies in that
same stage union. -/
private theorem stage_loop_range_subset
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (x : X) (hx : ∀ i, x ∈ O i)
    (S : FiniteIntersectionStage O)
    (γ : Path (stage_union_basepoint O x hx S) (stage_union_basepoint O x hx S)) :
    Set.range (γ.map continuous_subtype_val) ⊆ (FiniteIntersectionStage.union O S : Set X) := by
  -- Every point of the mapped loop comes from the stage subtype itself.
  intro y hy
  rcases hy with ⟨t, rfl⟩
  exact (γ t).2

/-- Lifting the ambient image of a literal stage loop back into the same
stage recovers the original stage loop. -/
private theorem ambient_loop_in_stage_of_stage_loop
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (x : X) (hx : ∀ i, x ∈ O i)
    (S : FiniteIntersectionStage O)
    (γ : Path (stage_union_basepoint O x hx S) (stage_union_basepoint O x hx S)) :
    ambient_loop_in_stage O x hx S
        (γ.map continuous_subtype_val)
        (stage_loop_range_subset O x hx S γ) =
      γ := by
  -- Both loops have the same stage-valued coordinate at every time.
  ext t
  rfl

/-- The finite-stage inclusion sends a literal stage loop class to the
class of the same loop viewed in `X`. -/
private theorem stage_union_to_ambient_hom_apply_stage_loop
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (x : X) (hx : ∀ i, x ∈ O i)
    (S : FiniteIntersectionStage O)
    (γ : Path (stage_union_basepoint O x hx S) (stage_union_basepoint O x hx S)) :
    (stage_union_to_ambient_hom O x hx S).hom (FundamentalGroup.fromPath ⟦γ⟧) =
      FundamentalGroup.fromPath ⟦γ.map continuous_subtype_val⟧ := by
  have hraw :=
    FundamentalGroup.mapOfEq_apply
      (f := (inclusion' (FiniteIntersectionStage.union O S)).hom)
      (h := stage_union_to_ambient_basepoint O x hx S)
      (p := FundamentalGroup.fromPath ⟦γ⟧)
  have hnorm :
      FundamentalGroup.fromPath
          ⟦((γ.map (inclusion' (FiniteIntersectionStage.union O S)).hom.continuous).cast
              (stage_union_to_ambient_basepoint O x hx S).symm
              (stage_union_to_ambient_basepoint O x hx S).symm)⟧ =
        FundamentalGroup.fromPath ⟦γ.map continuous_subtype_val⟧ := by
    -- Mapping the literal stage loop to `X` just forgets the subtype proof.
    exact congrArg FundamentalGroup.fromPath <|
      congrArg Path.Homotopic.Quotient.mk <| by
        ext t
        rfl
  -- Apply `mapOfEq_apply`, then normalize the mapped stage loop.
  exact hraw.trans hnorm

/-- The finite-stage inclusion sends the lifted ambient loop class back
to the original ambient loop class. -/
private theorem stage_union_to_ambient_hom_apply_ambient_loop
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (x : X) (hx : ∀ i, x ∈ O i)
    (S : FiniteIntersectionStage O)
    (γ : Path x x)
    (hγ : Set.range γ ⊆ (FiniteIntersectionStage.union O S : Set X)) :
    (stage_union_to_ambient_hom O x hx S).hom
        (FundamentalGroup.fromPath ⟦ambient_loop_in_stage O x hx S γ hγ⟧) =
      FundamentalGroup.fromPath ⟦γ⟧ := by
  have hraw :=
    FundamentalGroup.mapOfEq_apply
      (f := (inclusion' (FiniteIntersectionStage.union O S)).hom)
      (h := stage_union_to_ambient_basepoint O x hx S)
      (p := FundamentalGroup.fromPath ⟦ambient_loop_in_stage O x hx S γ hγ⟧)
  have hnorm :
      FundamentalGroup.fromPath
          ⟦(((ambient_loop_in_stage O x hx S γ hγ).map
                (inclusion' (FiniteIntersectionStage.union O S)).hom.continuous).cast
              (stage_union_to_ambient_basepoint O x hx S).symm
              (stage_union_to_ambient_basepoint O x hx S).symm)⟧ =
        FundamentalGroup.fromPath ⟦γ⟧ := by
    -- Forgetting the stage subtype recovers the original ambient loop.
    exact congrArg FundamentalGroup.fromPath <|
      congrArg Path.Homotopic.Quotient.mk <| by
        ext t
        rfl
  -- Apply `mapOfEq_apply`, then collapse back to the original ambient loop.
  exact hraw.trans hnorm

private theorem induction_on_loop {x : X} {motive : FundamentalGroup X x → Prop}
    (mk : ∀ γ : Path x x, motive (FundamentalGroup.fromPath ⟦γ⟧))
    (g : FundamentalGroup X x) : motive g :=
  Path.Homotopic.Quotient.ind
    (motive := fun q ↦ motive (FundamentalGroup.fromPath q)) mk (FundamentalGroup.toPath g)

/-- For a cover closed under nonempty finite intersections, every cocone on the finite-stage
fundamental groups admits a unique factorization through the ambient fundamental group. -/
private theorem finiteStageCocone_existsUnique
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (hO : TopologicalSpace.IsOpenCover O)
    (x : X) (hx : ∀ i, x ∈ O i)
    (hinter : ClosedUnderNonemptyFiniteIntersections O) :
    ∀ S : Cocone (finiteStageDiagram O x hx),
      ∃! d :
        (finiteStageCocone O x hx).pt ⟶ S.pt,
        ∀ T,
          (finiteStageCocone O x hx).ι.app T ≫ d =
            S.ι.app T := by
  intro C
  classical
  let chosen_stage : Path x x → FiniteIntersectionStage O := fun γ ↦
    Classical.choose (loop_image_subset_finite_intersection_closed_union O hO hinter γ)
  let chosen_stage_mem :
      ∀ γ : Path x x, Set.range γ ⊆ (FiniteIntersectionStage.union O (chosen_stage γ) : Set X) :=
    fun γ ↦ Classical.choose_spec (loop_image_subset_finite_intersection_closed_union O hO hinter γ)
  let stage_value :
      (γ : Path x x) →
        (T : FiniteIntersectionStage O) →
          Set.range γ ⊆ (FiniteIntersectionStage.union O T : Set X) → C.pt := fun γ T hγ ↦
    (C.ι.app T).hom (FundamentalGroup.fromPath ⟦ambient_loop_in_stage O x hx T γ hγ⟧)
  let raw_value : Path x x → C.pt := fun γ ↦
    stage_value γ (chosen_stage γ) (chosen_stage_mem γ)
  have raw_value_spec :
      ∀ (γ : Path x x) (T : FiniteIntersectionStage O)
        (hγ : Set.range γ ⊆ (FiniteIntersectionStage.union O T : Set X)),
        raw_value γ = stage_value γ T hγ := by
    -- The common-refinement comparison makes the chosen stage irrelevant.
    intro γ T hγ
    exact ambient_stage_value_eq_of_common_refinement O x hx hinter C γ (chosen_stage_mem γ) hγ
  have raw_value_respects :
      ∀ {γ₀ γ₁ : Path x x}, γ₀.Homotopic γ₁ → raw_value γ₀ = raw_value γ₁ := by
    intro γ₀ γ₁ hγ
    rcases hγ with ⟨H⟩
    obtain ⟨T, hH⟩ :=
      homotopy_image_subset_finite_intersection_closed_union O hO hinter H
    have hγ₀ : Set.range γ₀ ⊆ (FiniteIntersectionStage.union O T : Set X) :=
      path_range_subset_of_homotopy_source O T H hH
    have hγ₁ : Set.range γ₁ ⊆ (FiniteIntersectionStage.union O T : Set X) :=
      path_range_subset_of_homotopy_target O T H hH
    have hquot :
        FundamentalGroup.fromPath ⟦ambient_loop_in_stage O x hx T γ₀ hγ₀⟧ =
          FundamentalGroup.fromPath ⟦ambient_loop_in_stage O x hx T γ₁ hγ₁⟧ := by
      -- Lift the ambient homotopy to the chosen common stage and descend it to the quotient.
      apply congrArg FundamentalGroup.fromPath
      exact Quotient.sound (ambient_loop_in_stage_homotopic O x hx T H hH)
    calc
      raw_value γ₀ = stage_value γ₀ T hγ₀ := raw_value_spec γ₀ T hγ₀
      _ = stage_value γ₁ T hγ₁ := by
            exact congrArg (fun q ↦ (C.ι.app T).hom q) hquot
      _ = raw_value γ₁ := (raw_value_spec γ₁ T hγ₁).symm
  let quotient_value : Quotient (Path.Homotopic.setoid x x) → C.pt := fun q ↦
    Quotient.liftOn q raw_value fun _ _ h ↦ raw_value_respects h
  let dMonoid : FundamentalGroup X x →* C.pt :=
    { toFun := fun q ↦ quotient_value (FundamentalGroup.toPath q)
      map_one' := by
        -- Evaluate the ambient descendant on the constant loop inside any stage containing it.
        obtain ⟨T, hT⟩ :=
          loop_image_subset_finite_intersection_closed_union O hO hinter (Path.refl x)
        have href :
            ambient_loop_in_stage O x hx T (Path.refl x) hT =
              Path.refl (stage_union_basepoint O x hx T) := by
          ext t
          rfl
        calc
          quotient_value (FundamentalGroup.toPath (1 : FundamentalGroup X x)) =
            raw_value (Path.refl x) := rfl
          _ = stage_value (Path.refl x) T hT := raw_value_spec (Path.refl x) T hT
          _ = 1 := by
                change
                  (C.ι.app T).hom
                      (FundamentalGroup.fromPath ⟦ambient_loop_in_stage O x hx T (Path.refl x) hT⟧) =
                    1
                rw [href]
                change (C.ι.app T).hom 1 = 1
                exact (C.ι.app T).hom.map_one
      map_mul' := by
        intro a b
        induction a using induction_on_loop with
        | mk γ =>
            induction b using induction_on_loop with
            | mk δ =>
                -- Put both representative loops in one common stage and compute there.
                obtain ⟨Sγ, hγ⟩ :=
                  loop_image_subset_finite_intersection_closed_union O hO hinter γ
                obtain ⟨Sδ, hδ⟩ :=
                  loop_image_subset_finite_intersection_closed_union O hO hinter δ
                have hS_nonempty : (((Sγ : Finset ι) ∪ (Sδ : Finset ι)) : Finset ι).Nonempty := by
                  rcases Sγ.2.1 with ⟨i, hi⟩
                  exact ⟨i, Finset.mem_union.mpr (Or.inl hi)⟩
                obtain ⟨R, hR⟩ :=
                  ClosedUnderNonemptyFiniteIntersections.exists_nonempty_stage O hinter
                    ((Sγ : Finset ι) ∪ (Sδ : Finset ι)) hS_nonempty
                have hγR : Set.range γ ⊆ (FiniteIntersectionStage.union O R : Set X) := by
                  intro y hy
                  exact FiniteIntersectionStage.union_mono O
                    (fun i hi ↦ hR (Finset.mem_union.mpr (Or.inl hi))) (hγ hy)
                have hδR : Set.range δ ⊆ (FiniteIntersectionStage.union O R : Set X) := by
                  intro y hy
                  exact FiniteIntersectionStage.union_mono O
                    (fun i hi ↦ hR (Finset.mem_union.mpr (Or.inr hi))) (hδ hy)
                change raw_value (δ.trans γ) = raw_value γ * raw_value δ
                calc
                  raw_value (δ.trans γ) =
                      stage_value (δ.trans γ) R (path_trans_range_subset O R hδR hγR) :=
                    raw_value_spec (δ.trans γ) R (path_trans_range_subset O R hδR hγR)
                  _ = stage_value γ R hγR * stage_value δ R hδR := by
                        exact
                          ambient_stage_value_mul_of_common_stage O x hx C R γ δ hγR hδR
                  _ = raw_value γ * raw_value δ := by
                        rw [raw_value_spec γ R hγR, raw_value_spec δ R hδR] }
  let d :
      (finiteStageCocone O x hx).pt ⟶ C.pt :=
    GrpCat.ofHom dMonoid
  refine ⟨d, ?_, ?_⟩
  · intro T
    ext g
    induction g using induction_on_loop with
    | mk γ =>
        calc
          dMonoid
              (((finiteStageCocone O x hx).ι.app T).hom
                (FundamentalGroup.fromPath ⟦γ⟧)) =
            dMonoid (FundamentalGroup.fromPath ⟦γ.map continuous_subtype_val⟧) := by
              rw [finiteStageCocone_app_eq O x hx]
              exact congrArg dMonoid (stage_union_to_ambient_hom_apply_stage_loop O x hx T γ)
          _ = stage_value (γ.map continuous_subtype_val) T (stage_loop_range_subset O x hx T γ) := by
                exact raw_value_spec (γ.map continuous_subtype_val) T
                  (stage_loop_range_subset O x hx T γ)
          _ = (C.ι.app T).hom (FundamentalGroup.fromPath ⟦γ⟧) := by
                exact congrArg
                  (fun q ↦ (C.ι.app T).hom (FundamentalGroup.fromPath q))
                  (congrArg Path.Homotopic.Quotient.mk <|
                    ambient_loop_in_stage_of_stage_loop O x hx T γ)
  · intro ψ hψ
    ext g
    induction g using induction_on_loop with
    | mk γ =>
        obtain ⟨T, hγ⟩ :=
          loop_image_subset_finite_intersection_closed_union O hO hinter γ
        let loopClass :
            FundamentalGroup (FiniteIntersectionStage.union O T) (stage_union_basepoint O x hx T) :=
          FundamentalGroup.fromPath ⟦ambient_loop_in_stage O x hx T γ hγ⟧
        have hrestrict_apply :
            (((finiteStageCocone O x hx).ι.app T) ≫ ψ).hom
                loopClass =
              (C.ι.app T).hom loopClass := by
          -- Apply the assumed factorization equality at the stage containing `γ`.
          exact congrArg
            (fun k ↦ k.hom loopClass) (hψ T)
        have hraw :
            (C.ι.app T).hom loopClass =
              dMonoid (FundamentalGroup.fromPath ⟦γ⟧) := by
          -- The definition of `dMonoid` evaluates an ambient loop by any containing stage.
          exact (raw_value_spec γ T hγ).symm
        have hleft :
            ψ.hom (FundamentalGroup.fromPath ⟦γ⟧) =
              (((finiteStageCocone O x hx).ι.app T) ≫ ψ).hom
                loopClass := by
          rw [finiteStageCocone_app_eq O x hx]
          exact
            (congrArg ψ.hom
              (stage_union_to_ambient_hom_apply_ambient_loop O x hx T γ hγ)).symm
        exact hleft.trans (hrestrict_apply.trans hraw)

/-- For an open cover closed under nonempty finite intersections with common basepoint `x`,
the colimit of the groups `π₁(U_S, x)` over nonempty finite
intersection-closed subcollections `S` of the cover is the ambient fundamental group
`π₁(X, x)`. -/
-- By compactness, every loop in `X` and every homotopy between loops is
-- contained in some finite union `U_S` coming from a finite subcollection closed under nonempty
-- finite intersections. This lets one define the universal map out of `π₁(X, x)` by choosing a
-- sufficiently large `S` for each loop class, while the homotopy statement guarantees
-- well-definedness and compatibility with the transition maps, giving the colimit universal
-- property.
def finiteStageIsColimit
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (hO : TopologicalSpace.IsOpenCover O)
    (x : X) (hx : ∀ i, x ∈ O i)
    (hinter : ClosedUnderNonemptyFiniteIntersections O) :
    IsColimit (finiteStageCocone O x hx) :=
  IsColimit.ofExistsUnique
    (finiteStageCocone_existsUnique O hO x hx hinter)

/-- The canonical comparison from the ambient fundamental group to any cocone on the finite-stage
diagram factors each of the ambient inclusion maps. -/
-- Proof sketch: apply the universal property packaged by
-- `finiteStageIsColimit`; its `fac` field
-- gives the stated compatibility for each finite intersection-closed subcover.
theorem finiteStageIsColimit_desc_fac
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (hO : TopologicalSpace.IsOpenCover O)
    (x : X) (hx : ∀ i, x ∈ O i)
    (hinter : ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (finiteStageDiagram O x hx))
    (T : FiniteIntersectionStage O) :
    (finiteStageCocone O x hx).ι.app T ≫
        (finiteStageIsColimit
          O hO x hx hinter).desc S =
      S.ι.app T := by
  exact
    (finiteStageIsColimit
      O hO x hx hinter).fac S T

end FundamentalGroup
