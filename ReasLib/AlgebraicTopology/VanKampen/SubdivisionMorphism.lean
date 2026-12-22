/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ze Yuan, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Topology.OpenCover.FiniteIntersections
public import ReasLib.Topology.PathSubdivision
public import ReasLib.AlgebraicTopology.FundamentalGroupoid
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.CategoryTheory.Limits.IsLimit
public import Mathlib.Tactic

/-!
# Subdivision morphisms for an open cover

A cocone on the fundamental groupoids of the cover assigns compatible objects
on overlaps. Lifting subpaths into cover members and composing their images
defines `subdivision_morphism`. On a segment contained in one member, the
composite agrees with the image of the whole segment in that member.
-/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits
open Path.Homotopic.Quotient
open TopologicalSpace.Opens
open unitInterval
open scoped FundamentalGroupoid

noncomputable section

variable {ι : Type v} {X : Type u} [TopologicalSpace X]

/-- The diagram sending each member of an open cover to its fundamental groupoid. -/
abbrev fundamental_groupoid_cover_diagram
    (O : ι → TopologicalSpace.Opens (TopCat.of X)) :
    TopologicalSpace.IsOpenCover.Index O ⥤ Grpd :=
  inducedFunctor O ⋙ toTopCat (TopCat.of X) ⋙ π

/-- Naturality of the canonical inclusion functors from the fundamental groupoids of cover
elements into the fundamental groupoid of the ambient space. -/
-- Proof sketch: unravel a morphism in `TopologicalSpace.IsOpenCover.Index O` as an inclusion
-- `O i ⟶ O j`; the two
-- composites both send a path class in `O i` to the same path class in `X`, so functoriality of
-- `π` identifies them.
theorem fundamental_groupoid_cover_cocone_naturality
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    {i j : TopologicalSpace.IsOpenCover.Index O} (f : i ⟶ j) :
    (fundamental_groupoid_cover_diagram O).map f ≫
        πₘ (inclusion' (O j)) =
      πₘ (inclusion' (O i)) := by
  -- First identify the composite inclusion in `TopCat`.
  have hcomp : ((toTopCat (TopCat.of X)).map f.hom) ≫ inclusion' (O j) = inclusion' (O i) := by
    -- Both continuous maps are the subtype inclusion `O i ↪ X`.
    ext x
    rfl
  -- Then functoriality of `π` transports that equality to the induced functors on groupoids.
  change πₘ ((toTopCat (TopCat.of X)).map f.hom) ≫ πₘ (inclusion' (O j)) = πₘ (inclusion' (O i))
  simpa [FundamentalGroupoid.map_comp] using congrArg πₘ hcomp

/-- The canonical cocone from the fundamental groupoids of the members of an open cover to the
fundamental groupoid of the ambient space. -/
def fundamental_groupoid_cover_cocone
    (O : ι → TopologicalSpace.Opens (TopCat.of X)) :
    Cocone (fundamental_groupoid_cover_diagram O) where
  pt := πₓ (TopCat.of X)
  ι :=
    { app := fun i ↦ πₘ (inclusion' (O i))
      naturality := fun _ _ f ↦ fundamental_groupoid_cover_cocone_naturality O f }

/-- If a point lies in two chosen members of the cover, then any cocone
over the cover diagram assigns the same object of the target groupoid to that point from either
side of the overlap. -/
theorem cocone_object_eq_of_overlap_point
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {i j : TopologicalSpace.IsOpenCover.Index O} {x : X}
    (hx₁ : x ∈ O i) (hx₂ : x ∈ O j) :
    (S.ι.app i).obj ⟨x, hx₁⟩ = (S.ι.app j).obj ⟨x, hx₂⟩ := by
  classical
  -- Compare both chosen objects through the cover member realizing the binary overlap.
  obtain ⟨k, hk⟩ :=
    TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections.binary_intersection_member
      hinter i j
  have hxk : x ∈ O k := by
    rw [hk]
    exact ⟨hx₁, hx₂⟩
  have fki :=
    InducedCategory.homMk
      (homOfLE (show O k ≤ O i by rw [hk]; exact inf_le_left))
  have fkj :=
    InducedCategory.homMk
      (homOfLE (show O k ≤ O j by rw [hk]; exact inf_le_right))
  -- Naturality identifies the objects coming from the overlap with the objects coming from each
  -- side separately.
  have hwi := Functor.congr_obj (S.w fki) ⟨x, hxk⟩
  have hwj := Functor.congr_obj (S.w fkj) ⟨x, hxk⟩
  change (S.ι.app i).obj (((fundamental_groupoid_cover_diagram O).map fki).obj ⟨x, hxk⟩) =
      (S.ι.app k).obj ⟨x, hxk⟩ at hwi
  change (S.ι.app j).obj (((fundamental_groupoid_cover_diagram O).map fkj).obj ⟨x, hxk⟩) =
      (S.ι.app k).obj ⟨x, hxk⟩ at hwj
  have hmapi :
      ((fundamental_groupoid_cover_diagram O).map fki).obj ⟨x, hxk⟩ = ⟨x, hx₁⟩ := by
    rfl
  have hmapj :
      ((fundamental_groupoid_cover_diagram O).map fkj).obj ⟨x, hxk⟩ = ⟨x, hx₂⟩ := by
    rfl
  have hi : (S.ι.app i).obj ⟨x, hx₁⟩ = (S.ι.app k).obj ⟨x, hxk⟩ := by
    exact hwi
  have hj : (S.ι.app j).obj ⟨x, hx₂⟩ = (S.ι.app k).obj ⟨x, hxk⟩ := by
    exact hwj
  exact hi.trans hj.symm

/-- Choose one cover member containing a given point. -/
noncomputable def chosen_cover_index
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (hO : TopologicalSpace.IsOpenCover O) (x : X) :
    TopologicalSpace.IsOpenCover.Index O :=
  Classical.choose (hO.exists_mem x)

/-- The chosen cover member produced by `chosen_cover_index` does contain
the original point. -/
theorem mem_chosen_cover_index
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (hO : TopologicalSpace.IsOpenCover O) (x : X) :
    x ∈ O (chosen_cover_index O hO x) :=
  Classical.choose_spec (hO.exists_mem x)

/-- The object assigned to a point by first choosing one containing cover
member and then applying the corresponding cocone leg. -/
noncomputable abbrev chosen_cover_object
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (hO : TopologicalSpace.IsOpenCover O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    (x : X) : S.pt :=
  (S.ι.app (chosen_cover_index O hO x)).obj ⟨x, mem_chosen_cover_index O hO x⟩

/-- If a point already lies in a specified cover member, then the chosen
object attached to that point agrees with the object coming from that specified member. -/
theorem chosen_cover_object_eq_of_mem
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {i : TopologicalSpace.IsOpenCover.Index O} {x : X}
    (hx : x ∈ O i) :
    chosen_cover_object O hO S x = (S.ι.app i).obj ⟨x, hx⟩ := by
  -- Compare the chosen containing cover member with the explicitly supplied one on their overlap.
  simpa [chosen_cover_object] using
    cocone_object_eq_of_overlap_point hinter S
      (i := chosen_cover_index O hO x) (j := i)
      (hx₁ := mem_chosen_cover_index O hO x) (hx₂ := hx)

/-- If the range of a subpath lands in one open set, then the initial
endpoint of that subpath lies in the same open set. -/
theorem subpath_source_mem_of_range_subset
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    {x y : X} (γ : Path x y) (a b : I)
    {i : TopologicalSpace.IsOpenCover.Index O}
    (hsub : Set.range (γ.subpath a b) ⊆ O i) :
    γ a ∈ O i := by
  -- Evaluate the range inclusion at the left endpoint `0` of the subpath.
  exact hsub ⟨0, by simp⟩

/-- If the range of a subpath lands in one open set, then the terminal
endpoint of that subpath lies in the same open set. -/
theorem subpath_target_mem_of_range_subset
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    {x y : X} (γ : Path x y) (a b : I)
    {i : TopologicalSpace.IsOpenCover.Index O}
    (hsub : Set.range (γ.subpath a b) ⊆ O i) :
    γ b ∈ O i := by
  -- Evaluate the range inclusion at the right endpoint `1` of the subpath.
  exact hsub ⟨1, by simp⟩

/-- The underlying continuous map of a subordinate subpath can be
restricted to a fixed member of the cover. -/
noncomputable def lift_subpath_to_open_map
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    {x y : X} (γ : Path x y) (a b : I)
    (i : TopologicalSpace.IsOpenCover.Index O)
    (hsub : Set.range (γ.subpath a b) ⊆ O i) :
    C(I, O i) :=
  ⟨fun s ↦ ⟨γ.subpath a b s, hsub ⟨s, rfl⟩⟩,
    (γ.subpath a b).continuous.subtype_mk (fun s ↦ hsub ⟨s, rfl⟩)⟩

/-- The restricted continuous map starts at the expected endpoint in the
chosen open set. -/
theorem lift_subpath_to_open_map_source
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    {x y : X} (γ : Path x y) (a b : I)
    (i : TopologicalSpace.IsOpenCover.Index O)
    (hsub : Set.range (γ.subpath a b) ⊆ O i) :
    lift_subpath_to_open_map O γ a b i hsub 0 =
      ⟨γ a, subpath_source_mem_of_range_subset γ a b hsub⟩ := by
  -- Both subtype points have the same underlying value `γ a`.
  ext
  simp [lift_subpath_to_open_map]

/-- The restricted continuous map ends at the expected endpoint in the
chosen open set. -/
theorem lift_subpath_to_open_map_target
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    {x y : X} (γ : Path x y) (a b : I)
    (i : TopologicalSpace.IsOpenCover.Index O)
    (hsub : Set.range (γ.subpath a b) ⊆ O i) :
    lift_subpath_to_open_map O γ a b i hsub 1 =
      ⟨γ b, subpath_target_mem_of_range_subset γ a b hsub⟩ := by
  -- Both subtype points have the same underlying value `γ b`.
  ext
  simp [lift_subpath_to_open_map]

/-- A subpath whose range is contained in one cover member lifts to a
path in the subtype corresponding to that cover member. -/
noncomputable def lift_subpath_to_open
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    {x y : X} (γ : Path x y) (a b : I)
    (i : TopologicalSpace.IsOpenCover.Index O)
    (hsub : Set.range (γ.subpath a b) ⊆ O i) :
    Path
      (x := (⟨γ a, subpath_source_mem_of_range_subset γ a b hsub⟩ : O i))
      (y := (⟨γ b, subpath_target_mem_of_range_subset γ a b hsub⟩ : O i)) :=
  Path.mk
    (lift_subpath_to_open_map O γ a b i hsub)
    (lift_subpath_to_open_map_source O γ a b i hsub)
    (lift_subpath_to_open_map_target O γ a b i hsub)

/-- The lifted subpath has the expected underlying values in the ambient
space. -/
@[simp]
theorem lift_subpath_to_open_apply
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    {x y : X} (γ : Path x y) (a b s : I)
    (i : TopologicalSpace.IsOpenCover.Index O)
    (hsub : Set.range (γ.subpath a b) ⊆ O i) :
    ((lift_subpath_to_open O γ a b i hsub) s : X) = γ.subpath a b s := by
  rfl

/-- A smaller monotone subpath of a subpath already subordinate to one
cover member stays subordinate to that same cover member. -/
theorem subpath_range_subset_of_subpath_range_subset
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    {x y : X} (γ : Path x y)
    {a b c d : I} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    {i : TopologicalSpace.IsOpenCover.Index O}
    (hsub : Set.range (γ.subpath a b) ⊆ O i) :
    Set.range (γ.subpath c d) ⊆ O i := by
  -- Any point on the smaller subpath comes from a parameter in `[c, d]`, hence also from one in
  -- `[a, b]`, so the larger subpath's range containment applies.
  rw [Path.range_subpath_of_le γ c d hcd]
  intro z hz
  rcases hz with ⟨s, hs, rfl⟩
  have hab : a ≤ b := le_trans hac (le_trans hcd hdb)
  rw [Path.range_subpath_of_le γ a b hab] at hsub
  refine hsub ?_
  exact ⟨s, ⟨le_trans hac hs.1, le_trans hs.2 hdb⟩, rfl⟩

/-- One subpath segment landing in a single cover member induces a
morphism in the cocone target between the chosen objects at its endpoints. -/
noncomputable def local_subpath_morphism
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y) (a b : I)
    (i : TopologicalSpace.IsOpenCover.Index O)
    (hsub : Set.range (γ.subpath a b) ⊆ O i) :
    chosen_cover_object O hO S (γ a) ⟶ chosen_cover_object O hO S (γ b) :=
  eqToHom
      (chosen_cover_object_eq_of_mem hO hinter S
        (i := i) (x := γ a) (subpath_source_mem_of_range_subset γ a b hsub)) ≫
    (S.ι.app i).map (FundamentalGroupoid.fromPath ⟦lift_subpath_to_open O γ a b i hsub⟧) ≫
    eqToHom
      (chosen_cover_object_eq_of_mem hO hinter S
        (i := i) (x := γ b) (subpath_target_mem_of_range_subset γ a b hsub)).symm

/-- The endpoint-transported local segment morphism is heterogeneously
equal to the raw functor image of the lifted subpath inside the chosen cover member. -/
theorem local_subpath_morphism_heq_functor_map
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y) (a b : I)
    (i : TopologicalSpace.IsOpenCover.Index O)
    (hsub : Set.range (γ.subpath a b) ⊆ O i) :
    local_subpath_morphism O hO hinter S γ a b i hsub ≍
      (S.ι.app i).map (FundamentalGroupoid.fromPath ⟦lift_subpath_to_open O γ a b i hsub⟧) := by
  -- Remove the endpoint `eqToHom`s by viewing the local morphism as a conjugate of the raw map.
  exact
    (CategoryTheory.conj_eqToHom_iff_heq
      (local_subpath_morphism O hO hinter S γ a b i hsub)
      ((S.ι.app i).map (FundamentalGroupoid.fromPath ⟦lift_subpath_to_open O γ a b i hsub⟧))
      (chosen_cover_object_eq_of_mem hO hinter S
        (i := i) (x := γ a) (subpath_source_mem_of_range_subset γ a b hsub))
      (chosen_cover_object_eq_of_mem hO hinter S
        (i := i) (x := γ b) (subpath_target_mem_of_range_subset γ a b hsub))).1 rfl

/-- `local_subpath_morphism` is heterogeneously unchanged when only the
segment endpoints, the chosen cover label, and the subordinate proof are replaced by equal data. -/
theorem local_subpath_morphism_heq_of_eq
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y)
    {a a' b b' : I}
    {i i' : TopologicalSpace.IsOpenCover.Index O}
    (ha : a = a')
    (hb : b = b')
    (hi : i = i')
    {hsub : Set.range (γ.subpath a b) ⊆ O i}
    {hsub' : Set.range (γ.subpath a' b') ⊆ O i'} :
    local_subpath_morphism O hO hinter S γ a b i hsub ≍
      local_subpath_morphism O hO hinter S γ a' b' i' hsub' := by
  -- Reduce to the literally identical endpoint and label data, then discard the subordinate proof
  -- by proof irrelevance.
  subst ha
  subst hb
  subst hi
  have hproof : hsub = hsub' := Subsingleton.elim _ _
  subst hproof
  rfl

/-- Pointwise equal cover-subordinate subpaths inside one cover member
induce the same local segment morphism in the cocone target. -/
theorem local_subpath_morphism_heq_of_subpath_eq
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y x' y' : X}
    (γ : Path x y) (a b : I)
    (γ' : Path x' y') (a' b' : I)
    (i : TopologicalSpace.IsOpenCover.Index O)
    (hsub : Set.range (γ.subpath a b) ⊆ O i)
    (hsub' : Set.range (γ'.subpath a' b') ⊆ O i)
    (hseg : ∀ s : I, γ.subpath a b s = γ'.subpath a' b' s) :
    local_subpath_morphism O hO hinter S γ a b i hsub ≍
      local_subpath_morphism O hO hinter S γ' a' b' i hsub' := by
  let p := lift_subpath_to_open O γ a b i hsub
  let q := lift_subpath_to_open O γ' a' b' i hsub'
  have hpq : ∀ s : I, p s = q s := by
    -- The two lifted subtype paths agree pointwise because their ambient subpaths agree.
    intro s
    have hval : ((p s : O i) : X) = ((q s : O i) : X) := by
      change γ.subpath a b s = γ'.subpath a' b' s
      exact hseg s
    exact Subtype.ext hval
  let hs :
      ((⟨γ a, subpath_source_mem_of_range_subset γ a b hsub⟩ : O i)) =
        ((⟨γ' a', subpath_source_mem_of_range_subset γ' a' b' hsub'⟩ : O i)) := by
    -- Evaluate the pointwise equality at the source parameter.
    simpa [p, q] using hpq 0
  let ht :
      ((⟨γ b, subpath_target_mem_of_range_subset γ a b hsub⟩ : O i)) =
        ((⟨γ' b', subpath_target_mem_of_range_subset γ' a' b' hsub'⟩ : O i)) := by
    -- Evaluate the pointwise equality at the target parameter.
    simpa [p, q] using hpq 1
  have hpath_heq :
      FundamentalGroupoid.fromPath ⟦p⟧ ≍
        FundamentalGroupoid.fromPath ⟦q⟧ := by
    -- Inside the fixed open set `O i`, pointwise equal lifted paths define the same path class.
    exact
      (ContinuousMap.Homotopy.heq_path_of_eq_image
        (X₁ := TopCat.of (O i))
        (X₂ := TopCat.of (O i))
        (Y := TopCat.of (O i))
        (f := ContinuousMap.id _)
        (g := ContinuousMap.id _)
        (p := p)
        (q := q)
        hpq)
  have hpath_eq :
      FundamentalGroupoid.fromPath ⟦p⟧ =
        eqToHom (congrArg FundamentalGroupoid.mk hs) ≫
          FundamentalGroupoid.fromPath ⟦q⟧ ≫
          eqToHom (congrArg FundamentalGroupoid.mk ht).symm := by
    -- Convert the local path-class HEq into the conjugation form expected after applying `S.ι.app i`.
    exact
      (CategoryTheory.conj_eqToHom_iff_heq
        (FundamentalGroupoid.fromPath ⟦p⟧)
        (FundamentalGroupoid.fromPath ⟦q⟧)
        (congrArg FundamentalGroupoid.mk hs)
        (congrArg FundamentalGroupoid.mk ht)).2 hpath_heq
  have hraw :
      (S.ι.app i).map (FundamentalGroupoid.fromPath ⟦p⟧) ≍
        (S.ι.app i).map (FundamentalGroupoid.fromPath ⟦q⟧) := by
    -- Map the conjugation formula through the cocone leg on `O i` and remove the resulting
    -- endpoint transports.
    have hmap := congrArg (fun f ↦ (S.ι.app i).map f) hpath_eq
    change
      (S.ι.app i).map (FundamentalGroupoid.fromPath ⟦p⟧) =
        (S.ι.app i).map
          (eqToHom (congrArg FundamentalGroupoid.mk hs) ≫
            FundamentalGroupoid.fromPath ⟦q⟧ ≫
            eqToHom (congrArg FundamentalGroupoid.mk ht).symm) at hmap
    erw [Functor.map_comp, Functor.map_comp, CategoryTheory.eqToHom_map,
      CategoryTheory.eqToHom_map] at hmap
    exact
      (CategoryTheory.conj_eqToHom_iff_heq
        ((S.ι.app i).map (FundamentalGroupoid.fromPath ⟦p⟧))
        ((S.ι.app i).map (FundamentalGroupoid.fromPath ⟦q⟧))
        (congrArg (S.ι.app i).obj (congrArg FundamentalGroupoid.mk hs))
        (congrArg (S.ι.app i).obj (congrArg FundamentalGroupoid.mk ht))).1 hmap
  have hleft :
      local_subpath_morphism O hO hinter S γ a b i hsub ≍
        (S.ι.app i).map (FundamentalGroupoid.fromPath ⟦p⟧) := by
    -- Normalize the first local morphism to its raw functor image.
    simpa [p] using local_subpath_morphism_heq_functor_map hO hinter S γ a b i hsub
  have hright :
      local_subpath_morphism O hO hinter S γ' a' b' i hsub' ≍
        (S.ι.app i).map (FundamentalGroupoid.fromPath ⟦q⟧) := by
    -- Do the same normalization for the second local morphism.
    simpa [q] using local_subpath_morphism_heq_functor_map hO hinter S γ' a' b' i hsub'
  -- Both local morphisms reduce to the same raw image in the cocone target.
  exact hleft.trans (hraw.trans hright.symm)

/-- A local subpath with equal endpoints contributes the identity
morphism in the cocone target. -/
theorem local_subpath_morphism_eq_id_of_eq_endpoints
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y)
    (a : I)
    (i : TopologicalSpace.IsOpenCover.Index O)
    (hsub : Set.range (γ.subpath a a) ⊆ O i) :
    local_subpath_morphism O hO hinter S γ a a i hsub =
      𝟙 (chosen_cover_object O hO S (γ a)) := by
  let p := lift_subpath_to_open O γ a a i hsub
  have hp : p = Path.refl ((⟨γ a, subpath_source_mem_of_range_subset γ a a hsub⟩ : O i)) := by
    -- A lifted subpath with identical endpoints is pointwise the constant path in the chosen open
    -- set.
    apply Path.ext
    funext s
    ext
    simpa [p] using
      (lift_subpath_to_open_apply (O := O) (γ := γ) (a := a) (b := a) (s := s) (i := i)
        (hsub := hsub))
  have hraw :
      local_subpath_morphism O hO hinter S γ a a i hsub ≍
        (S.ι.app i).map (FundamentalGroupoid.fromPath ⟦p⟧) := by
    -- First remove the endpoint conjugations from the local morphism.
    simpa [p] using local_subpath_morphism_heq_functor_map hO hinter S γ a a i hsub
  have hrefl :
      FundamentalGroupoid.fromPath ⟦p⟧ =
        𝟙 (FundamentalGroupoid.mk ((⟨γ a, subpath_source_mem_of_range_subset γ a a hsub⟩ : O i))) := by
    -- The degenerate lifted path represents the identity in the local fundamental groupoid.
    rw [hp, FundamentalGroupoid.id_eq_path_refl]
  have hmap_id :
      (S.ι.app i).map (FundamentalGroupoid.fromPath ⟦p⟧) =
        𝟙 ((S.ι.app i).obj
          (FundamentalGroupoid.mk ((⟨γ a, subpath_source_mem_of_range_subset γ a a hsub⟩ : O i)))) := by
    -- Functoriality sends the local identity path class to the identity morphism in the cocone
    -- target.
    have hmap_eq :
        (S.ι.app i).map (FundamentalGroupoid.fromPath ⟦p⟧) =
          (S.ι.app i).map
            (𝟙 (FundamentalGroupoid.mk
              ((⟨γ a, subpath_source_mem_of_range_subset γ a a hsub⟩ : O i)))) :=
      congrArg (fun f ↦ (S.ι.app i).map f) hrefl
    exact hmap_eq.trans ((S.ι.app i).map_id _)
  have hobj :
      (S.ι.app i).obj
          (FundamentalGroupoid.mk ((⟨γ a, subpath_source_mem_of_range_subset γ a a hsub⟩ : O i))) =
        chosen_cover_object O hO S (γ a) := by
    -- The endpoint object computed inside `O i` is the chosen endpoint object.
    exact
      (chosen_cover_object_eq_of_mem hO hinter S
        (i := i) (x := γ a) (subpath_source_mem_of_range_subset γ a a hsub)).symm
  have hid :
      𝟙 ((S.ι.app i).obj
          (FundamentalGroupoid.mk ((⟨γ a, subpath_source_mem_of_range_subset γ a a hsub⟩ : O i)))) ≍
        𝟙 (chosen_cover_object O hO S (γ a)) := by
    -- Transport the identity morphism along the endpoint-object equality.
    exact
      (CategoryTheory.eqToHom_heq_id_dom
        ((S.ι.app i).obj
          (FundamentalGroupoid.mk ((⟨γ a, subpath_source_mem_of_range_subset γ a a hsub⟩ : O i))))
        (chosen_cover_object O hO S (γ a))
        hobj).symm.trans
      (CategoryTheory.eqToHom_heq_id_cod
        ((S.ι.app i).obj
          (FundamentalGroupoid.mk ((⟨γ a, subpath_source_mem_of_range_subset γ a a hsub⟩ : O i))))
        (chosen_cover_object O hO S (γ a))
        hobj)
  exact eq_of_heq (hraw.trans (hmap_id.heq.trans hid))

/-- A finite cover-subordinate subdivision of a path determines the
composite of its local segment morphisms between the chosen objects at the endpoints. -/
noncomputable def subdivision_morphism
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y) :
    ∀ {n : ℕ},
      (t : Fin (n + 1) → I) →
      (u : Fin n → TopologicalSpace.IsOpenCover.Index O) →
      (∀ k : Fin n, Set.range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ O (u k)) →
      ((chosen_cover_object O hO S (γ (t 0))) ⟶
        (chosen_cover_object O hO S (γ (t (Fin.last n)))))
  | 0, _t, _u, _hu => 𝟙 _
  | n + 1, t, u, hu =>
      subdivision_morphism O hO hinter S γ
          (t := fun k ↦ t k.castSucc)
          (u := fun k ↦ u k.castSucc)
          (fun k : Fin n ↦ hu k.castSucc) ≫
        local_subpath_morphism O hO hinter S γ
          (t (Fin.castSucc (Fin.last n)))
          (t (Fin.last (n + 1)))
          (u (Fin.last n))
          (hu (Fin.last n))

/-- A subdivision with a single interval is already the corresponding
local segment morphism. -/
theorem subdivision_morphism_single_interval_heq_local
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y)
    (t : Fin 2 → I)
    (u : Fin 1 → TopologicalSpace.IsOpenCover.Index O)
    (hu : ∀ k : Fin 1, Set.range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ O (u k)) :
    subdivision_morphism O hO hinter S γ
        (t := t)
        (u := u)
        hu ≍
      local_subpath_morphism O hO hinter S γ
        (t 0)
        (t (Fin.last 1))
        (u (Fin.last 0))
        (hu (Fin.last 0)) := by
  -- A one-interval subdivision has trivial recursive part, so the unique local factor is all
  -- that remains after unfolding `subdivision_morphism`.
  simp [subdivision_morphism]

/-- If one whole subpath lies in a chosen cover member, then splitting it
at an intermediate breakpoint gives a concatenation homotopic, inside that same open set, to the
original lifted subpath. -/
theorem lifted_subpath_trans_homotopic_in_open
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    {x y : X} (γ : Path x y)
    (a c b : I) (hac : a ≤ c) (hcb : c ≤ b)
    (i : TopologicalSpace.IsOpenCover.Index O)
    (hsub : Set.range (γ.subpath a b) ⊆ O i) :
    Path.Homotopic
      ((lift_subpath_to_open O γ a c i
          (subpath_range_subset_of_subpath_range_subset γ le_rfl hac hcb hsub)).trans
        (lift_subpath_to_open O γ c b i
          (subpath_range_subset_of_subpath_range_subset γ hac hcb le_rfl hsub)))
      (lift_subpath_to_open O γ a b i hsub) := by
  let hsub_ac :=
    subpath_range_subset_of_subpath_range_subset γ le_rfl hac hcb hsub
  let hsub_cb :=
    subpath_range_subset_of_subpath_range_subset γ hac hcb le_rfl hsub
  let p_ac := lift_subpath_to_open O γ a c i hsub_ac
  let p_cb := lift_subpath_to_open O γ c b i hsub_cb
  let p_ab := lift_subpath_to_open O γ a b i hsub
  -- First lift the ambient breakpoint-insertion homotopy into the chosen cover member.
  have h_refl :
      Path.Homotopic
        (p_ac.trans p_cb)
        (p_ab.trans
          (Path.refl ((⟨γ b, subpath_target_mem_of_range_subset γ a b hsub⟩ : O i)))) := by
    let H := Path.Homotopy.subpathTransSubpathRefl γ a c b
    refine ⟨
      { toFun := fun x ↦ ⟨H x, ?_⟩
        continuous_toFun := H.continuous_toFun.subtype_mk (fun x ↦ ?_)
        map_zero_left := ?_
        map_one_left := ?_
        prop' := ?_ }⟩
    · let s : I := Set.Icc.convexComb c b x.1
      have hs_lower : c ≤ s := Set.Icc.le_convexComb hcb x.1
      have hs_upper : s ≤ b := Set.Icc.convexComb_le hcb x.1
      have hleft :
          Set.range (γ.subpath a s) ⊆ O i :=
        subpath_range_subset_of_subpath_range_subset γ le_rfl
          (le_trans hac hs_lower) hs_upper hsub
      have hright :
          Set.range (γ.subpath s b) ⊆ O i :=
        subpath_range_subset_of_subpath_range_subset γ
          (le_trans hac hs_lower) hs_upper le_rfl hsub
      have htrans :
          Set.range (((γ.subpath a s).trans (γ.subpath s b)) : Path (γ a) (γ b)) ⊆ O i := by
        rw [Path.trans_range]
        intro z hz
        rcases hz with hz | hz
        · exact hleft hz
        · exact hright hz
      exact htrans ⟨x.2, rfl⟩
    · let s : I := Set.Icc.convexComb c b x.1
      have hs_lower : c ≤ s := Set.Icc.le_convexComb hcb x.1
      have hs_upper : s ≤ b := Set.Icc.convexComb_le hcb x.1
      have hleft :
          Set.range (γ.subpath a s) ⊆ O i :=
        subpath_range_subset_of_subpath_range_subset γ le_rfl
          (le_trans hac hs_lower) hs_upper hsub
      have hright :
          Set.range (γ.subpath s b) ⊆ O i :=
        subpath_range_subset_of_subpath_range_subset γ
          (le_trans hac hs_lower) hs_upper le_rfl hsub
      have htrans :
          Set.range (((γ.subpath a s).trans (γ.subpath s b)) : Path (γ a) (γ b)) ⊆ O i := by
        rw [Path.trans_range]
        intro z hz
        rcases hz with hz | hz
        · exact hleft hz
        · exact hright hz
      exact htrans ⟨x.2, rfl⟩
    · intro t
      ext
      change H (0, t) = (((p_ac.trans p_cb) t : O i) : X)
      calc
        H (0, t) = ((γ.subpath a c).trans (γ.subpath c b)) t := by
          simp
        _ = (((p_ac.trans p_cb) t : O i) : X) := by
          rw [Path.trans_apply, Path.trans_apply]
          split_ifs <;> rfl
    · intro t
      ext
      change H (1, t) = (((p_ab.trans (Path.refl ((⟨γ b,
        subpath_target_mem_of_range_subset γ a b hsub⟩ : O i))) ) t : O i) : X)
      calc
        H (1, t) = ((γ.subpath a b).trans (Path.refl (γ b))) t := by
          simp
        _ = (((p_ab.trans (Path.refl ((⟨γ b,
            subpath_target_mem_of_range_subset γ a b hsub⟩ : O i))) ) t : O i) : X) := by
          rw [Path.trans_apply, Path.trans_apply]
          split_ifs <;> rfl
    · intro t s hs
      rcases hs with rfl | rfl
      · ext
        simp [H]
      · ext
        simp [H]
  -- Then remove the redundant terminal constant segment with the standard homotopy.
  exact Path.Homotopic.trans h_refl (Path.Homotopic.trans_refl p_ab)

/-- When two consecutive subdivision pieces lie in the same cover member,
their associated cocone-target morphisms compose to the morphism of the unsplit piece. -/
theorem local_subpath_morphism_trans
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y)
    (a c b : I) (hac : a ≤ c) (hcb : c ≤ b)
    (i : TopologicalSpace.IsOpenCover.Index O)
    (hsub : Set.range (γ.subpath a b) ⊆ O i) :
    local_subpath_morphism O hO hinter S γ a c i
        (subpath_range_subset_of_subpath_range_subset γ le_rfl hac hcb hsub) ≫
      local_subpath_morphism O hO hinter S γ c b i
        (subpath_range_subset_of_subpath_range_subset γ hac hcb le_rfl hsub) =
      local_subpath_morphism O hO hinter S γ a b i hsub := by
  let hsub_ac :=
    subpath_range_subset_of_subpath_range_subset γ le_rfl hac hcb hsub
  let hsub_cb :=
    subpath_range_subset_of_subpath_range_subset γ hac hcb le_rfl hsub
  let p_ac := lift_subpath_to_open O γ a c i hsub_ac
  let p_cb := lift_subpath_to_open O γ c b i hsub_cb
  let p_ab := lift_subpath_to_open O γ a b i hsub
  -- Normalize both local pieces to raw functor images before composing them.
  have hleft :
      local_subpath_morphism O hO hinter S γ a c i hsub_ac ≍
        (S.ι.app i).map (FundamentalGroupoid.fromPath ⟦p_ac⟧) := by
    simpa [hsub_ac, p_ac] using
      local_subpath_morphism_heq_functor_map hO hinter S γ a c i hsub_ac
  have hright :
      local_subpath_morphism O hO hinter S γ c b i hsub_cb ≍
        (S.ι.app i).map (FundamentalGroupoid.fromPath ⟦p_cb⟧) := by
    simpa [hsub_cb, p_cb] using
      local_subpath_morphism_heq_functor_map hO hinter S γ c b i hsub_cb
  have hcomp :
      local_subpath_morphism O hO hinter S γ a c i hsub_ac ≫
          local_subpath_morphism O hO hinter S γ c b i hsub_cb ≍
        (S.ι.app i).map (FundamentalGroupoid.fromPath ⟦p_ac⟧) ≫
          (S.ι.app i).map (FundamentalGroupoid.fromPath ⟦p_cb⟧) := by
    -- The heq normalization lets the midpoint transports disappear before any path algebra.
    refine
      CategoryTheory.heq_comp
        (chosen_cover_object_eq_of_mem hO hinter S
          (i := i) (x := γ a) (subpath_source_mem_of_range_subset γ a b hsub))
        (chosen_cover_object_eq_of_mem hO hinter S
          (i := i) (x := γ c) (subpath_target_mem_of_range_subset γ a c hsub_ac))
        (chosen_cover_object_eq_of_mem hO hinter S
          (i := i) (x := γ b) (subpath_target_mem_of_range_subset γ a b hsub))
        ?_ ?_
    · exact hleft
    · exact hright
  have hpath_eq :
      FundamentalGroupoid.fromPath ⟦p_ac⟧ ≫
          FundamentalGroupoid.fromPath ⟦p_cb⟧ =
        FundamentalGroupoid.fromPath ⟦p_ab⟧ := by
    -- The concatenated lifted segment and the unsplit lifted segment define the same local path
    -- class because they are homotopic rel endpoints inside `O i`.
    rw [FundamentalGroupoid.comp_eq]
    calc
      Path.Homotopic.Quotient.trans
          (FundamentalGroupoid.fromPath ⟦p_ac⟧)
          (FundamentalGroupoid.fromPath ⟦p_cb⟧) =
        FundamentalGroupoid.fromPath ⟦p_ac.trans p_cb⟧ := by
          simp [FundamentalGroupoid.fromPath]
      _ = FundamentalGroupoid.fromPath ⟦p_ab⟧ := by
          exact
            (FundamentalGroupoid.fromPath_eq_iff_homotopic (p_ac.trans p_cb) p_ab).2
              (lifted_subpath_trans_homotopic_in_open γ a c b hac hcb i hsub)
  have hmap :
      (S.ι.app i).map (FundamentalGroupoid.fromPath ⟦p_ac⟧) ≫
          (S.ι.app i).map (FundamentalGroupoid.fromPath ⟦p_cb⟧) =
        (S.ι.app i).map (FundamentalGroupoid.fromPath ⟦p_ab⟧) := by
    -- Inside one open set, functoriality and the lifted breakpoint-insertion homotopy identify
    -- the concatenated local image with the unsplit local image.
    have hmap' :
        (S.ι.app i).map
            (FundamentalGroupoid.fromPath ⟦p_ac⟧ ≫
              FundamentalGroupoid.fromPath ⟦p_cb⟧) =
          (S.ι.app i).map (FundamentalGroupoid.fromPath ⟦p_ab⟧) := by
      exact congrArg (fun f ↦ (S.ι.app i).map f) hpath_eq
    calc
      (S.ι.app i).map (FundamentalGroupoid.fromPath ⟦p_ac⟧) ≫
          (S.ι.app i).map (FundamentalGroupoid.fromPath ⟦p_cb⟧) =
        (S.ι.app i).map
          (FundamentalGroupoid.fromPath ⟦p_ac⟧ ≫
            FundamentalGroupoid.fromPath ⟦p_cb⟧) := by
          exact ((S.ι.app i).map_comp _ _).symm
      _ = (S.ι.app i).map (FundamentalGroupoid.fromPath ⟦p_ab⟧) := hmap'
  -- Reinsert the endpoint conjugations for the unsplit segment only at the end.
  exact
    (CategoryTheory.conj_eqToHom_iff_heq
      (local_subpath_morphism O hO hinter S γ a c i hsub_ac ≫
        local_subpath_morphism O hO hinter S γ c b i hsub_cb)
      ((S.ι.app i).map (FundamentalGroupoid.fromPath ⟦p_ab⟧))
      (chosen_cover_object_eq_of_mem hO hinter S
        (i := i) (x := γ a) (subpath_source_mem_of_range_subset γ a b hsub))
      (chosen_cover_object_eq_of_mem hO hinter S
        (i := i) (x := γ b) (subpath_target_mem_of_range_subset γ a b hsub))).2
      (hcomp.trans hmap.heq)

/-- If a chosen overlap member maps into a cover member `O i`, then the
local segment morphism computed in `O i` agrees with the one computed in that overlap member. -/
theorem local_subpath_morphism_eq_of_overlap_member
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y) (a b : I)
    (i : TopologicalSpace.IsOpenCover.Index O)
    (k' : TopologicalSpace.IsOpenCover.Index O)
    (fki : k' ⟶ i)
    (hsub_i : Set.range (γ.subpath a b) ⊆ O i)
    (hsub_k : Set.range (γ.subpath a b) ⊆ O k')
    (hmapi :
      ((fundamental_groupoid_cover_diagram O).map fki).map
          (FundamentalGroupoid.fromPath ⟦lift_subpath_to_open O γ a b k' hsub_k⟧) =
        FundamentalGroupoid.fromPath ⟦lift_subpath_to_open O γ a b i hsub_i⟧) :
    local_subpath_morphism O hO hinter S γ a b i hsub_i =
      local_subpath_morphism O hO hinter S γ a b k' hsub_k := by
  let mk :=
    FundamentalGroupoid.fromPath ⟦lift_subpath_to_open O γ a b k' hsub_k⟧
  have hnat :
      (S.ι.app i).map (((fundamental_groupoid_cover_diagram O).map fki).map mk) =
        eqToHom
            (Functor.congr_obj (S.w fki)
              (FundamentalGroupoid.mk
                ⟨γ a, subpath_source_mem_of_range_subset γ a b hsub_k⟩)) ≫
          (S.ι.app k').map mk ≫
            eqToHom
              (Functor.congr_obj (S.w fki)
                (FundamentalGroupoid.mk
                  ⟨γ b, subpath_target_mem_of_range_subset γ a b hsub_k⟩)).symm := by
    -- Evaluate cocone naturality at the concrete lifted path class inside the overlap member.
    exact Functor.congr_hom (S.w fki) mk
  have hraw_eq :
      (S.ι.app i).map (FundamentalGroupoid.fromPath ⟦lift_subpath_to_open O γ a b i hsub_i⟧) =
        eqToHom
            (Functor.congr_obj (S.w fki)
              (FundamentalGroupoid.mk
                ⟨γ a, subpath_source_mem_of_range_subset γ a b hsub_k⟩)) ≫
          (S.ι.app k').map mk ≫
        eqToHom
              (Functor.congr_obj (S.w fki)
                (FundamentalGroupoid.mk
                  ⟨γ b, subpath_target_mem_of_range_subset γ a b hsub_k⟩)).symm := by
    -- Replace the mapped overlap path by the chosen representative in `O i`.
    have hmapi' :
        ((fundamental_groupoid_cover_diagram O).map fki).map mk =
          FundamentalGroupoid.fromPath ⟦lift_subpath_to_open O γ a b i hsub_i⟧ := by
      simpa [mk] using! hmapi
    rw [hmapi'] at hnat
    simpa [mk] using! hnat
  have hraw :
      (S.ι.app i).map (FundamentalGroupoid.fromPath ⟦lift_subpath_to_open O γ a b i hsub_i⟧) ≍
        (S.ι.app k').map mk := by
    -- The naturality equality is exactly a conjugation by endpoint object equalities.
    exact
      (CategoryTheory.conj_eqToHom_iff_heq
        ((S.ι.app i).map (FundamentalGroupoid.fromPath ⟦lift_subpath_to_open O γ a b i hsub_i⟧))
        ((S.ι.app k').map mk)
        (Functor.congr_obj (S.w fki)
          (FundamentalGroupoid.mk
            ⟨γ a, subpath_source_mem_of_range_subset γ a b hsub_k⟩))
        (Functor.congr_obj (S.w fki)
          (FundamentalGroupoid.mk
            ⟨γ b, subpath_target_mem_of_range_subset γ a b hsub_k⟩))).1 hraw_eq
  have hi :
      local_subpath_morphism O hO hinter S γ a b i hsub_i ≍
        (S.ι.app i).map (FundamentalGroupoid.fromPath ⟦lift_subpath_to_open O γ a b i hsub_i⟧) := by
    -- Remove the chosen-endpoint conjugations from the `O i` local morphism.
    simpa using local_subpath_morphism_heq_functor_map hO hinter S γ a b i hsub_i
  have hk :
      local_subpath_morphism O hO hinter S γ a b k' hsub_k ≍
        (S.ι.app k').map mk := by
    -- Do the same normalization for the overlap-member local morphism.
    simpa [mk] using! local_subpath_morphism_heq_functor_map hO hinter S γ a b k' hsub_k
  -- With both sides normalized to raw functor images, heterogeneous equality collapses to an
  -- ordinary equality because the endpoint objects of the local morphisms already agree.
  exact eq_of_heq (hi.trans (hraw.trans hk.symm))

/-- If one subpath lies in two cover members, the corresponding local
segment morphism in the cocone target is independent of which overlap label is chosen. -/
theorem local_subpath_morphism_eq_of_overlap
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y) (a b : I)
    (i j : TopologicalSpace.IsOpenCover.Index O)
    (hsub_i : Set.range (γ.subpath a b) ⊆ O i)
    (hsub_j : Set.range (γ.subpath a b) ⊆ O j) :
    local_subpath_morphism O hO hinter S γ a b i hsub_i =
      local_subpath_morphism O hO hinter S γ a b j hsub_j := by
  classical
  obtain ⟨k, hk⟩ :=
    TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections.binary_intersection_member
      hinter i j
  let k' : TopologicalSpace.IsOpenCover.Index O := k
  let hsub_k : Set.range (γ.subpath a b) ⊆ O k' := by
    -- The same subpath lands in the binary overlap because it lands in both members separately.
    rw [hk]
    intro z hz
    exact ⟨hsub_i hz, hsub_j hz⟩
  have hleki : O k' ≤ O i := by
    -- The overlap is contained in each of its two factors.
    intro z hz
    exact (show z ∈ O i ∧ z ∈ O j by simpa [k', hk] using hz).1
  have hlekj : O k' ≤ O j := by
    -- The same overlap containment also gives the second projection.
    intro z hz
    exact (show z ∈ O i ∧ z ∈ O j by simpa [k', hk] using hz).2
  let fki : k' ⟶ i := InducedCategory.homMk (homOfLE hleki)
  let fkj : k' ⟶ j := InducedCategory.homMk (homOfLE hlekj)
  have hmapi :
      ((fundamental_groupoid_cover_diagram O).map fki).map
          (FundamentalGroupoid.fromPath ⟦lift_subpath_to_open O γ a b k' hsub_k⟧) =
        FundamentalGroupoid.fromPath ⟦lift_subpath_to_open O γ a b i hsub_i⟧ := by
    -- Mapping the common lifted path along the overlap inclusion just forgets the extra proof.
    rfl
  have hmapj :
      ((fundamental_groupoid_cover_diagram O).map fkj).map
          (FundamentalGroupoid.fromPath ⟦lift_subpath_to_open O γ a b k' hsub_k⟧) =
        FundamentalGroupoid.fromPath ⟦lift_subpath_to_open O γ a b j hsub_j⟧ := by
    -- The same simplification works for the second inclusion from the overlap.
    rfl
  have hi_to_k :=
    local_subpath_morphism_eq_of_overlap_member hO hinter S γ a b i k' fki hsub_i hsub_k hmapi
  have hj_to_k :=
    local_subpath_morphism_eq_of_overlap_member hO hinter S γ a b j k' fkj hsub_j hsub_k hmapj
  exact hi_to_k.trans hj_to_k.symm

/-- Once the breakpoint tuple is fixed, the subdivision composite is
independent of which subordinate cover label is chosen on each segment. -/
theorem subdivision_morphism_eq_of_same_points
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y)
    {n : ℕ}
    (t : Fin (n + 1) → I)
    (u v : Fin n → TopologicalSpace.IsOpenCover.Index O)
    (hu : ∀ k : Fin n, Set.range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ O (u k))
    (hv : ∀ k : Fin n, Set.range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ O (v k)) :
    subdivision_morphism O hO hinter S γ
        (t := t)
        (u := u)
        hu =
      subdivision_morphism O hO hinter S γ
        (t := t)
        (u := v)
        hv := by
  induction n with
  | zero =>
      -- With no nontrivial segments, both subdivision composites are identities.
      rfl
  | succ n ih =>
      -- Unfold one recursive step so the induction hypothesis handles the prefix and the overlap
      -- lemma compares the terminal local segment.
      rw [subdivision_morphism, subdivision_morphism]
      have hprefix :=
        ih
          (t := fun k ↦ t k.castSucc)
          (u := fun k ↦ u k.castSucc)
          (v := fun k ↦ v k.castSucc)
          (hu := fun k : Fin n ↦ hu k.castSucc)
          (hv := fun k : Fin n ↦ hv k.castSucc)
      have hlast :=
        local_subpath_morphism_eq_of_overlap hO hinter S γ
          (t (Fin.castSucc (Fin.last n)))
          (t (Fin.last (n + 1)))
          (u (Fin.last n))
          (v (Fin.last n))
          (hu (Fin.last n))
          (hv (Fin.last n))
      simp [hprefix, hlast]

/-- For fixed subdivision points and labels, `subdivision_morphism`
does not depend on which proof family witnesses that each segment stays inside the chosen cover
member. -/
theorem subdivision_morphism_subordinate_proof_irrel
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y)
    {n : ℕ}
    (t : Fin (n + 1) → I)
    (u : Fin n → TopologicalSpace.IsOpenCover.Index O)
    (hu hu' : ∀ k : Fin n, Set.range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ O (u k)) :
    subdivision_morphism O hO hinter S γ
        (t := t)
        (u := u)
        hu =
      subdivision_morphism O hO hinter S γ
        (t := t)
        (u := u)
        hu' := by
  -- The subordinate family is a `Pi`-type of proofs, so proof irrelevance identifies any two
  -- witnesses before `subdivision_morphism` ever inspects them computationally.
  have hproof : hu = hu' := Subsingleton.elim _ _
  subst hproof
  rfl

/-- `subdivision_morphism` is heterogeneously unchanged when the
subdivision point tuple and label tuple are replaced by equal data. -/
theorem subdivision_morphism_heq_of_eq
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y)
    {n : ℕ}
    {t t' : Fin (n + 1) → I}
    {u u' : Fin n → TopologicalSpace.IsOpenCover.Index O}
    (ht : t = t')
    (hu : u = u')
    {hsub : ∀ k : Fin n, Set.range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ O (u k)}
    {hsub' : ∀ k : Fin n, Set.range (γ.subpath (t' k.castSucc) (t' k.succ)) ⊆ O (u' k)} :
    subdivision_morphism O hO hinter S γ
        (t := t)
        (u := u)
        hsub ≍
      subdivision_morphism O hO hinter S γ
        (t := t')
        (u := u')
        hsub' := by
  -- After rewriting the point and label tuples, the only remaining difference is the proof family,
  -- which disappears by proof irrelevance.
  cases ht
  cases hu
  have hproof : hsub = hsub' := Subsingleton.elim _ _
  subst hproof
  rfl

/-- `subdivision_morphism` is heterogeneously unchanged when the
subdivision length is transported along an equality and the point and label tuples are casted
accordingly. -/
theorem subdivision_morphism_heq_of_cast_eq
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y)
    {n n' : ℕ}
    (hn : n = n')
    {t : Fin (n + 1) → I}
    {u : Fin n → TopologicalSpace.IsOpenCover.Index O}
    {t' : Fin (n' + 1) → I}
    {u' : Fin n' → TopologicalSpace.IsOpenCover.Index O}
    (ht : t = fun q ↦ t' (Fin.cast (congrArg Nat.succ hn) q))
    (hu : u = fun q ↦ u' (Fin.cast hn q))
    {hsub : ∀ k : Fin n, Set.range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ O (u k)}
    {hsub' : ∀ k : Fin n', Set.range (γ.subpath (t' k.castSucc) (t' k.succ)) ⊆ O (u' k)} :
    subdivision_morphism O hO hinter S γ
        (t := t)
        (u := u)
        hsub ≍
      subdivision_morphism O hO hinter S γ
        (t := t')
        (u := u')
        hsub' := by
  -- Reduce the length transport to the already-proved same-length comparison.
  cases hn
  simp at ht hu
  exact subdivision_morphism_heq_of_eq hO hinter S γ ht hu

/-- Mapping the full subpath `γ.subpath 0 1` differs from mapping `γ`
only by the endpoint transports forced by `Path.subpath_zero_one`. -/
theorem functor_map_fromPath_subpath_zero_one_heq
    {Y : Type*} [TopologicalSpace Y]
    {C : Type*} [Category C]
    (d : πₓ (TopCat.of Y) ⥤ C)
    {x y : Y} (γ : Path x y) :
    d.map (FundamentalGroupoid.fromPath ⟦γ.subpath 0 1⟧) ≍
      d.map (FundamentalGroupoid.fromPath ⟦γ⟧) := by
  have hcast :
      FundamentalGroupoid.fromPath ⟦γ.subpath 0 1⟧ =
        eqToHom (congrArg FundamentalGroupoid.mk γ.source) ≫
          FundamentalGroupoid.fromPath ⟦γ⟧ ≫
          eqToHom (congrArg FundamentalGroupoid.mk γ.target).symm := by
    -- Rewrite the full subpath as the endpoint-cast of `γ`, then use the standard
    -- `FundamentalGroupoid.fromPath` transport formula.
    rw [Path.subpath_zero_one]
    simpa [FundamentalGroupoid.fromPath] using
      (FundamentalGroupoid.conj_eqToHom (p := ⟦γ⟧) γ.source γ.target).symm
  exact
    (CategoryTheory.conj_eqToHom_iff_heq
      (d.map (FundamentalGroupoid.fromPath ⟦γ.subpath 0 1⟧))
      (d.map (FundamentalGroupoid.fromPath ⟦γ⟧))
      (congrArg d.obj (congrArg FundamentalGroupoid.mk γ.source))
      (congrArg d.obj (congrArg FundamentalGroupoid.mk γ.target))).1 <|
      by
        -- Apply `d` to the endpoint-transport identity and normalize the resulting `eqToHom`s.
        rw [hcast]
        change d.map (eqToHom (congrArg FundamentalGroupoid.mk γ.source) ≫
          (FundamentalGroupoid.fromPath ⟦γ⟧ ≫
            eqToHom (congrArg FundamentalGroupoid.mk γ.target).symm)) = _
        erw [d.map_comp, d.map_comp, CategoryTheory.eqToHom_map, CategoryTheory.eqToHom_map]

/-- The subdivision data chosen by `Classical.choose` for a path. -/
noncomputable abbrev chosen_subdivision_data
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (hO : TopologicalSpace.IsOpenCover O)
    {x y : X} (γ : Path x y) :=
  path_subdivision_data_of_open_cover O hO γ

/-- The chosen subdivision length attached to a path. -/
noncomputable abbrev chosen_subdivision_length
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (hO : TopologicalSpace.IsOpenCover O)
    {x y : X} (γ : Path x y) : ℕ :=
  Classical.choose (chosen_subdivision_data O hO γ)

/-- The chosen breakpoint tuple attached to a path. -/
noncomputable abbrev chosen_subdivision_points
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (hO : TopologicalSpace.IsOpenCover O)
    {x y : X} (γ : Path x y) :
    Fin (chosen_subdivision_length O hO γ + 1) → I :=
  Classical.choose (Classical.choose_spec (chosen_subdivision_data O hO γ))

/-- The chosen breakpoint tuple starts at `0`. -/
theorem chosen_subdivision_points_zero
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (hO : TopologicalSpace.IsOpenCover O)
    {x y : X} (γ : Path x y) :
    chosen_subdivision_points O hO γ 0 = 0 := by
  -- Unpack the first component of the chosen subdivision data.
  exact (Classical.choose_spec (Classical.choose_spec (chosen_subdivision_data O hO γ))).1

/-- The chosen breakpoint tuple ends at `1`. -/
theorem chosen_subdivision_points_last
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (hO : TopologicalSpace.IsOpenCover O)
    {x y : X} (γ : Path x y) :
    chosen_subdivision_points O hO γ (Fin.last (chosen_subdivision_length O hO γ)) = 1 := by
  -- The second component of the chosen subdivision data records the terminal breakpoint.
  exact (Classical.choose_spec (Classical.choose_spec (chosen_subdivision_data O hO γ))).2.1

/-- The chosen cover-label tuple for the chosen subdivision of a path. -/
noncomputable abbrev chosen_subdivision_labels
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (hO : TopologicalSpace.IsOpenCover O)
    {x y : X} (γ : Path x y) :
    Fin (chosen_subdivision_length O hO γ) → TopologicalSpace.IsOpenCover.Index O :=
  Classical.choose ((Classical.choose_spec (Classical.choose_spec (chosen_subdivision_data O hO γ))).2.2.2)

/-- Each chosen subdivision segment stays inside its chosen cover
member. -/
theorem chosen_subdivision_subordinate
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (hO : TopologicalSpace.IsOpenCover O)
    {x y : X} (γ : Path x y) :
    ∀ k : Fin (chosen_subdivision_length O hO γ),
      Set.range
          (γ.subpath
            ((chosen_subdivision_points O hO γ) k.castSucc)
            ((chosen_subdivision_points O hO γ) k.succ)) ⊆
        O ((chosen_subdivision_labels O hO γ) k) := by
  -- The final component of the chosen subdivision package is exactly the subordinate proof family.
  exact
    Classical.choose_spec
      ((Classical.choose_spec (Classical.choose_spec (chosen_subdivision_data O hO γ))).2.2.2)

/-- The chosen subdivision starts at the source of the path. -/
theorem chosen_subdivision_source_eq
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (hO : TopologicalSpace.IsOpenCover O)
    {x y : X} (γ : Path x y) :
    γ (chosen_subdivision_points O hO γ 0) = x := by
  -- Rewrite the initial chosen breakpoint to `0`.
  simp [chosen_subdivision_points_zero O hO γ]

/-- The chosen subdivision ends at the target of the path. -/
theorem chosen_subdivision_target_eq
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (hO : TopologicalSpace.IsOpenCover O)
    {x y : X} (γ : Path x y) :
    γ (chosen_subdivision_points O hO γ (Fin.last (chosen_subdivision_length O hO γ))) = y := by
  -- Rewrite the final chosen breakpoint to `1`.
  simp [chosen_subdivision_points_last O hO γ]

/-- The chosen subdivision of a path has at least one
interval, because its first breakpoint is `0` and its last breakpoint is `1`. -/
theorem chosen_subdivision_length_ne_zero
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (hO : TopologicalSpace.IsOpenCover O)
    {x y : X} (γ : Path x y) :
    chosen_subdivision_length O hO γ ≠ 0 := by
  -- If the chosen subdivision had length `0`, its first and last breakpoints would coincide,
  -- contradicting the endpoint normalization `0` and `1`.
  intro hzero
  let n := chosen_subdivision_length O hO γ
  let t := chosen_subdivision_points O hO γ
  have h0 : t 0 = 0 := by
    simpa [n, t] using chosen_subdivision_points_zero O hO γ
  have h1 : t (Fin.last n) = 1 := by
    simpa [n, t] using chosen_subdivision_points_last O hO γ
  have hlast0 : (Fin.last n : Fin (n + 1)) = 0 := by
    simp [n, hzero]
  have h1' : t 0 = 1 := by
    simpa [hlast0] using h1
  simp [h1'] at h0

/-- The chosen breakpoint tuple attached to a path is monotone. -/
theorem chosen_subdivision_points_monotone
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (hO : TopologicalSpace.IsOpenCover O)
    {x y : X} (γ : Path x y) :
    Monotone (chosen_subdivision_points O hO γ) := by
  -- The monotonicity witness is one of the components stored in the chosen subdivision package.
  exact (Classical.choose_spec (Classical.choose_spec (chosen_subdivision_data O hO γ))).2.2.1

/-- The representative-level morphism obtained by applying the chosen
subdivision construction to a path. -/
noncomputable abbrev chosen_subdivision_morphism
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y) :
    chosen_cover_object O hO S x ⟶ chosen_cover_object O hO S y :=
  eqToHom
      (congrArg (fun z : X ↦ chosen_cover_object O hO S z)
        (chosen_subdivision_source_eq O hO γ).symm) ≫
    subdivision_morphism O hO hinter S γ
      (t := chosen_subdivision_points O hO γ)
      (u := chosen_subdivision_labels O hO γ)
      (chosen_subdivision_subordinate O hO γ) ≫
    eqToHom
      (congrArg (fun z : X ↦ chosen_cover_object O hO S z)
        (chosen_subdivision_target_eq O hO γ))

/-- The subdivision composite attached to an explicit subdivision,
viewed after transporting its endpoints to the chosen endpoint objects of the whole path. -/
noncomputable abbrev normalized_subdivision_morphism
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y)
    {n : ℕ}
    (t : Fin (n + 1) → I)
    (u : Fin n → TopologicalSpace.IsOpenCover.Index O)
    (hu : ∀ k : Fin n, Set.range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ O (u k))
    (hx : γ (t 0) = x)
    (hy : γ (t (Fin.last n)) = y) :
    chosen_cover_object O hO S x ⟶ chosen_cover_object O hO S y :=
  eqToHom (congrArg (fun z : X ↦ chosen_cover_object O hO S z) hx).symm ≫
    subdivision_morphism O hO hinter S γ
      (t := t)
      (u := u)
      hu ≫
    eqToHom (congrArg (fun z : X ↦ chosen_cover_object O hO S z) hy)

/-- If a whole subdivided ambient subpath already lies in one chosen
cover member, then the recursive subdivision composite collapses to the corresponding single local
segment morphism in that member. -/
theorem subdivision_morphism_eq_local_subpath_morphism_of_range_subset
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y)
    {n : ℕ}
    (t : Fin (n + 1) → I)
    (u : Fin n → TopologicalSpace.IsOpenCover.Index O)
    (hu : ∀ k : Fin n, Set.range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ O (u k))
    (hmono : Monotone t)
    (hn : n ≠ 0)
    (i : TopologicalSpace.IsOpenCover.Index O)
    (hsub : Set.range (γ.subpath (t 0) (t (Fin.last n))) ⊆ O i) :
    subdivision_morphism O hO hinter S γ
        (t := t)
        (u := u)
        hu =
      local_subpath_morphism O hO hinter S γ
        (t 0)
        (t (Fin.last n))
        i
        hsub := by
  rcases Nat.exists_eq_succ_of_ne_zero hn with ⟨m, rfl⟩
  induction m with
  | zero =>
      -- With one subdivision interval, the recursive composite is already the terminal local
      -- segment, so only the cover label has to be changed to the ambient label `i`.
      change
        𝟙 (chosen_cover_object O hO S (γ (t 0))) ≫
            local_subpath_morphism O hO hinter S γ
              (t 0)
              (t (Fin.last 1))
              (u (Fin.last 0))
              (hu (Fin.last 0)) =
          local_subpath_morphism O hO hinter S γ
            (t 0)
            (t (Fin.last 1))
            i
            hsub
      simp
      simpa using
        local_subpath_morphism_eq_of_overlap hO hinter S γ
          (t 0)
          (t (Fin.last 1))
          (u (Fin.last 0))
          i
          (hu (Fin.last 0))
          hsub
  | succ m ih =>
      have hzero_le_prefix :
          t 0 ≤ t (Fin.castSucc (Fin.last (m + 1))) := by
        exact hmono (by simp)
      have hprefix_le_last :
          t (Fin.castSucc (Fin.last (m + 1))) ≤ t (Fin.last (m + 2)) := by
        exact hmono (Fin.le_last _)
      have hprefix_sub :
          Set.range
              (γ.subpath (t 0) (t (Fin.castSucc (Fin.last (m + 1))))) ⊆
            O i := by
        -- The prefix still lies in the ambient open because it is a smaller subpath of the full
        -- ambient segment.
        exact
          subpath_range_subset_of_subpath_range_subset γ
            le_rfl
            hzero_le_prefix
            hprefix_le_last
            hsub
      have hlast_sub :
          Set.range
              (γ.subpath
                (t (Fin.castSucc (Fin.last (m + 1))))
                (t (Fin.last (m + 2)))) ⊆
            O i := by
        -- The terminal interval is another smaller subpath of the same ambient segment.
        exact
          subpath_range_subset_of_subpath_range_subset γ
            hzero_le_prefix
            hprefix_le_last
            le_rfl
            hsub
      have hprefix_eq :
          subdivision_morphism O hO hinter S γ
              (t := fun k : Fin (m + 2) ↦ t k.castSucc)
              (u := fun k : Fin (m + 1) ↦ u k.castSucc)
              (fun k : Fin (m + 1) ↦ hu k.castSucc) =
            local_subpath_morphism O hO hinter S γ
              (t 0)
              (t (Fin.castSucc (Fin.last (m + 1))))
              i
              hprefix_sub := by
        -- Apply the induction hypothesis to the unchanged prefix subdivision.
        simpa using
          (ih
            (t := fun k : Fin (m + 2) ↦ t k.castSucc)
            (u := fun k : Fin (m + 1) ↦ u k.castSucc)
            (hu := fun k : Fin (m + 1) ↦ hu k.castSucc)
            (hmono := fun a b hab ↦ hmono hab)
            (hn := by simp)
            (hsub := hprefix_sub))
      have hlast_eq :
          local_subpath_morphism O hO hinter S γ
              (t (Fin.castSucc (Fin.last (m + 1))))
              (t (Fin.last (m + 2)))
              (u (Fin.last (m + 1)))
              (hu (Fin.last (m + 1))) =
            local_subpath_morphism O hO hinter S γ
              (t (Fin.castSucc (Fin.last (m + 1))))
              (t (Fin.last (m + 2)))
              i
              hlast_sub := by
        -- The final interval also lies in `O i`, so the terminal local morphism is independent
        -- of whether it is labelled by `u (Fin.last _)` or by `i`.
        exact
          local_subpath_morphism_eq_of_overlap hO hinter S γ
            (t (Fin.castSucc (Fin.last (m + 1))))
            (t (Fin.last (m + 2)))
            (u (Fin.last (m + 1)))
            i
            (hu (Fin.last (m + 1)))
            hlast_sub
      have hcollapse :
          local_subpath_morphism O hO hinter S γ
              (t 0)
              (t (Fin.castSucc (Fin.last (m + 1))))
              i
              hprefix_sub ≫
            local_subpath_morphism O hO hinter S γ
              (t (Fin.castSucc (Fin.last (m + 1))))
              (t (Fin.last (m + 2)))
              i
              hlast_sub =
          local_subpath_morphism O hO hinter S γ
            (t 0)
            (t (Fin.last (m + 2)))
            i
            hsub := by
        -- Once both pieces use the same ambient label `i`, they telescope back to the full
        -- unsplit segment.
        exact
          local_subpath_morphism_trans hO hinter S γ
            (t 0)
            (t (Fin.castSucc (Fin.last (m + 1))))
            (t (Fin.last (m + 2)))
            hzero_le_prefix
            hprefix_le_last
            i
            hsub
      -- The recursive subdivision composite is exactly the prefix composite followed by the final
      -- local segment, so the prefix-collapse and label-independence lemmas reduce it to
      -- `hcollapse`.
      rw [subdivision_morphism]
      rw [hprefix_eq, hlast_eq]
      exact hcollapse

/-- If a path already lies in one chosen cover member, the
chosen-subdivision composite agrees with the cocone leg applied to that local path class. -/
theorem chosen_subdivision_morphism_eq_cover_leg_map
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {i : TopologicalSpace.IsOpenCover.Index O}
    {x y : O i} (γ : Path x y) :
    chosen_subdivision_morphism O hO hinter S
        (γ.map (show Continuous ((↑) : O i → X) by continuity)) =
      eqToHom (chosen_cover_object_eq_of_mem hO hinter S (i := i) (x := x)
        (show (x : X) ∈ O i by exact x.property)) ≫
        (S.ι.app i).map (FundamentalGroupoid.fromPath ⟦γ⟧) ≫
      eqToHom (chosen_cover_object_eq_of_mem hO hinter S (i := i) (x := y)
        (show (y : X) ∈ O i by exact y.property)).symm := by
  let γX : Path (x : X) y := γ.map (show Continuous ((↑) : O i → X) by continuity)
  let n := chosen_subdivision_length O hO γX
  let t := chosen_subdivision_points O hO γX
  let u := chosen_subdivision_labels O hO γX
  have h0 : t 0 = 0 := by
    -- The chosen subdivision starts at the initial endpoint of the ambient image path.
    simpa [n, t, γX] using chosen_subdivision_points_zero O hO γX
  have h1 : t (Fin.last n) = 1 := by
    -- The chosen subdivision ends at the terminal endpoint of the ambient image path.
    simpa [n, t, γX] using chosen_subdivision_points_last O hO γX
  have hlen : n ≠ 0 := by
    -- A chosen subdivision of a path inside one cover member cannot be trivial, because its first
    -- breakpoint is `0` while its last breakpoint is `1`.
    intro hzero
    have hlast0 : (Fin.last n : Fin (n + 1)) = 0 := by
      simp [n, hzero]
    have h1' : t 0 = 1 := by
      simpa [hlast0] using h1
    simp [h1'] at h0
  have hsub :
      Set.range (γX.subpath (t 0) (t (Fin.last n))) ⊆ O i := by
    -- Every point of the chosen ambient subpath still comes from the original subtype-valued path
    -- `γ`, so it stays inside `O i`.
    intro z hz
    rcases hz with ⟨s, rfl⟩
    exact ((γ.subpath (t 0) (t (Fin.last n)) s)).property
  have hcollapse :=
    subdivision_morphism_eq_local_subpath_morphism_of_range_subset hO hinter S
      (γ := γX)
      (t := t)
      (u := u)
      (hu := chosen_subdivision_subordinate O hO γX)
      (hmono := chosen_subdivision_points_monotone O hO γX)
      (hn := hlen)
      (i := i)
      (hsub := hsub)
  have hsub01 : Set.range (γX.subpath 0 1) ⊆ O i := by
    -- The full ambient image path also stays inside `O i`.
    intro z hz
    rcases hz with ⟨s, rfl⟩
    exact ((γ.subpath 0 1 s)).property
  have hchosen_raw :
      chosen_subdivision_morphism O hO hinter S γX ≍
        subdivision_morphism O hO hinter S γX
          (t := t)
          (u := u)
          (chosen_subdivision_subordinate O hO γX) := by
    -- Strip off the endpoint transports in `chosen_subdivision_morphism`.
    exact
      (CategoryTheory.conj_eqToHom_iff_heq
        (chosen_subdivision_morphism O hO hinter S γX)
        (subdivision_morphism O hO hinter S γX
          (t := t)
          (u := u)
          (chosen_subdivision_subordinate O hO γX))
        (congrArg (fun z : X ↦ chosen_cover_object O hO S z)
          (chosen_subdivision_source_eq O hO γX).symm)
        (congrArg (fun z : X ↦ chosen_cover_object O hO S z)
          (chosen_subdivision_target_eq O hO γX).symm)).1 rfl
  have hlocal01 :
      local_subpath_morphism O hO hinter S γX
          (t 0)
          (t (Fin.last n))
          i
          hsub ≍
        local_subpath_morphism O hO hinter S γX
          0
          1
          i
          hsub01 := by
    -- Rewrite the chosen endpoints to `0` and `1` without changing the local morphism.
    simpa [γX, n, t] using
      (local_subpath_morphism_heq_of_eq hO hinter S γX h0 h1 rfl
        (hsub := hsub)
        (hsub' := hsub01))
  have hlift_eq : lift_subpath_to_open O γX 0 1 i hsub01 = γ.subpath 0 1 := by
    -- Lifting the full ambient image path back into `O i` simply recovers the original subtype
    -- path restricted to the whole interval.
    ext s
    rfl
  have hmap_heq :
      (S.ι.app i).map (FundamentalGroupoid.fromPath ⟦lift_subpath_to_open O γX 0 1 i hsub01⟧) ≍
        (S.ι.app i).map (FundamentalGroupoid.fromPath ⟦γ⟧) := by
    -- Replace the lifted full subpath by `γ.subpath 0 1`, then normalize that full subpath back
    -- to `γ` inside the local fundamental groupoid of `O i`.
    rw [hlift_eq]
    exact functor_map_fromPath_subpath_zero_one_heq (S.ι.app i) γ
  have hchosen_heq :
      chosen_subdivision_morphism O hO hinter S γX ≍
        (S.ι.app i).map (FundamentalGroupoid.fromPath ⟦γ⟧) := by
    -- Collapse the chosen subdivision to one local segment, normalize that segment to the full
    -- interval `[0,1]`, and then compare its raw map with the cocone-leg image of `γ`.
    refine hchosen_raw.trans ?_
    refine hcollapse.heq.trans ?_
    refine hlocal01.trans ?_
    simpa [γX, hsub01] using
      (local_subpath_morphism_heq_functor_map hO hinter S γX 0 1 i hsub01).trans hmap_heq
  -- Reinsert the endpoint transports corresponding to the chosen source and target objects.
  exact
    (CategoryTheory.conj_eqToHom_iff_heq
      (chosen_subdivision_morphism O hO hinter S γX)
      ((S.ι.app i).map (FundamentalGroupoid.fromPath ⟦γ⟧))
      (chosen_cover_object_eq_of_mem hO hinter S (i := i) (x := x)
        (show (x : X) ∈ O i by exact x.property))
      (chosen_cover_object_eq_of_mem hO hinter S (i := i) (x := y)
        (show (y : X) ∈ O i by exact y.property))).2 hchosen_heq

/-- Inside one cover member, endpoint-fixed homotopic paths induce the
same chosen-subdivision composite in the ambient cocone target. -/
theorem chosen_subdivision_morphism_eq_of_homotopic_in_cover
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {i : TopologicalSpace.IsOpenCover.Index O}
    {x y : O i} {γ γ' : Path x y}
    (hγ : Path.Homotopic γ γ') :
    chosen_subdivision_morphism O hO hinter S
        (γ.map (show Continuous ((↑) : O i → X) by continuity)) =
      chosen_subdivision_morphism O hO hinter S
        (γ'.map (show Continuous ((↑) : O i → X) by continuity)) := by
  have hcover :
      chosen_subdivision_morphism O hO hinter S
          (γ.map (show Continuous ((↑) : O i → X) by continuity)) =
        eqToHom (chosen_cover_object_eq_of_mem hO hinter S (i := i) (x := x)
          (show (x : X) ∈ O i by exact x.property)) ≫
          (S.ι.app i).map (FundamentalGroupoid.fromPath ⟦γ⟧) ≫
        eqToHom (chosen_cover_object_eq_of_mem hO hinter S (i := i) (x := y)
          (show (y : X) ∈ O i by exact y.property)).symm := by
    -- Normalize the chosen subdivision of the ambient image path to the cocone leg on `O i`.
    simpa using
      chosen_subdivision_morphism_eq_cover_leg_map
        (hO := hO)
        (hinter := hinter)
        (S := S)
        (i := i)
        (x := x)
        (y := y)
        (γ := γ)
  have hcover' :
      chosen_subdivision_morphism O hO hinter S
          (γ'.map (show Continuous ((↑) : O i → X) by continuity)) =
        eqToHom (chosen_cover_object_eq_of_mem hO hinter S (i := i) (x := x)
          (show (x : X) ∈ O i by exact x.property)) ≫
          (S.ι.app i).map (FundamentalGroupoid.fromPath ⟦γ'⟧) ≫
        eqToHom (chosen_cover_object_eq_of_mem hO hinter S (i := i) (x := y)
          (show (y : X) ∈ O i by exact y.property)).symm := by
    -- The same endpoint transports appear for any other path in the same local object pair.
    simpa using
      chosen_subdivision_morphism_eq_cover_leg_map
        (hO := hO)
        (hinter := hinter)
        (S := S)
        (i := i)
        (x := x)
        (y := y)
        (γ := γ')
  have hmap :
      (S.ι.app i).map (FundamentalGroupoid.fromPath ⟦γ⟧) =
        (S.ι.app i).map (FundamentalGroupoid.fromPath ⟦γ'⟧) := by
    -- Once both paths live in the same open, homotopy invariance is already available locally.
    exact FundamentalGroupoid.map_eq_of_homotopic_paths (U := O i) (F := S.ι.app i) hγ
  calc
    chosen_subdivision_morphism O hO hinter S
        (γ.map (show Continuous ((↑) : O i → X) by continuity)) =
      eqToHom (chosen_cover_object_eq_of_mem hO hinter S (i := i) (x := x)
        (show (x : X) ∈ O i by exact x.property)) ≫
        (S.ι.app i).map (FundamentalGroupoid.fromPath ⟦γ⟧) ≫
      eqToHom (chosen_cover_object_eq_of_mem hO hinter S (i := i) (x := y)
        (show (y : X) ∈ O i by exact y.property)).symm := hcover
    _ =
      eqToHom (chosen_cover_object_eq_of_mem hO hinter S (i := i) (x := x)
        (show (x : X) ∈ O i by exact x.property)) ≫
        (S.ι.app i).map (FundamentalGroupoid.fromPath ⟦γ'⟧) ≫
      eqToHom (chosen_cover_object_eq_of_mem hO hinter S (i := i) (x := y)
        (show (y : X) ∈ O i by exact y.property)).symm := by
      simpa [Category.assoc] using
        congrArg
          (fun f ↦
            eqToHom (chosen_cover_object_eq_of_mem hO hinter S (i := i) (x := x)
              (show (x : X) ∈ O i by exact x.property)) ≫
              f ≫
            eqToHom (chosen_cover_object_eq_of_mem hO hinter S (i := i) (x := y)
              (show (y : X) ∈ O i by exact y.property)).symm)
          hmap
    _ =
      chosen_subdivision_morphism O hO hinter S
        (γ'.map (show Continuous ((↑) : O i → X) by continuity)) := hcover'.symm

/-- Once the breakpoint tuple and endpoint transports are fixed, the
normalized subdivision composite is independent of which subordinate cover label is chosen on each
segment. -/
theorem normalized_subdivision_morphism_eq_of_same_points
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y)
    {n : ℕ}
    (t : Fin (n + 1) → I)
    (u v : Fin n → TopologicalSpace.IsOpenCover.Index O)
    (hu : ∀ k : Fin n, Set.range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ O (u k))
    (hv : ∀ k : Fin n, Set.range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ O (v k))
    (hx : γ (t 0) = x)
    (hy : γ (t (Fin.last n)) = y) :
    normalized_subdivision_morphism O hO hinter S γ t u hu hx hy =
      normalized_subdivision_morphism O hO hinter S γ t v hv hx hy := by
  -- The endpoint transports are identical on both sides, so only the raw subdivision composite
  -- depends on the cover labels.
  rw [normalized_subdivision_morphism, normalized_subdivision_morphism]
  rw [subdivision_morphism_eq_of_same_points hO hinter S γ t u v hu hv]

/-- Any monotone contiguous slice of a subdivision tuple whose whole
range stays inside one cover member can be repackaged as an explicit subdivision collapsing to the
single local morphism of that slice. -/
theorem exists_monotone_slice_subdivision_eq_local_subpath_morphism
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y)
    {N : ℕ}
    (w : Fin (N + 1) → I)
    (hwmono : Monotone w)
    (a b : Fin (N + 1))
    (hab : a < b)
    (i : TopologicalSpace.IsOpenCover.Index O)
    (hsub : Set.range (γ.subpath (w a) (w b)) ⊆ O i) :
    ∃ M : ℕ,
      ∃ s : Fin (M + 1) → I,
        ∃ _hM : M ≠ 0,
          ∃ _hs0 : s 0 = w a,
            ∃ _hs1 : s (Fin.last M) = w b,
              ∃ _hsmono : Monotone s,
                ∃ v : Fin M → TopologicalSpace.IsOpenCover.Index O,
                  ∃ hv :
                    ∀ k : Fin M,
                      Set.range (γ.subpath (s k.castSucc) (s k.succ)) ⊆ O (v k),
                    subdivision_morphism O hO hinter S γ
                        (t := s)
                        (u := v)
                        hv ≍
                      local_subpath_morphism O hO hinter S γ (w a) (w b) i hsub := by
  let M := b.1 - a.1
  let idx : Fin (M + 1) → Fin (N + 1) := fun q ↦
    ⟨a.1 + q.1, by
      have hq : q.1 < M + 1 := q.is_lt
      dsimp [M] at hq ⊢
      omega⟩
  let s : Fin (M + 1) → I := fun q ↦ w (idx q)
  let v : Fin M → TopologicalSpace.IsOpenCover.Index O := fun _ ↦ i
  have hM : M ≠ 0 := by
    -- The slice has positive length because `a < b`.
    dsimp [M]
    omega
  have hidx0 : idx 0 = a := by
    ext
    simp [idx, M]
  have hidx1 : idx (Fin.last M) = b := by
    ext
    dsimp [idx, M]
    omega
  have hs0 : s 0 = w a := by
    -- The slice starts at the left endpoint.
    simp [s, hidx0]
  have hs1 : s (Fin.last M) = w b := by
    -- The slice ends at the right endpoint.
    simp [s, hidx1]
  have hsmono : Monotone s := by
    -- The packaged slice inherits monotonicity from the ambient tuple.
    intro p q hpq
    exact hwmono (by
      change (a.1 + p.1 : ℕ) ≤ a.1 + q.1
      exact Nat.add_le_add_left hpq a.1)
  have hv :
      ∀ k : Fin M,
        Set.range (γ.subpath (s k.castSucc) (s k.succ)) ⊆ O (v k) := by
    intro k
    have hleft : w a ≤ s k.castSucc := by
      -- Every slice interval starts to the right of the slice source.
      exact hwmono (by
        change (a.1 : ℕ) ≤ a.1 + k.castSucc.1
        omega)
    have hmid : s k.castSucc ≤ s k.succ := by
      -- Consecutive slice breakpoints remain ordered.
      exact hsmono (Fin.castSucc_le_succ k)
    have hright : s k.succ ≤ w b := by
      -- Every slice interval ends to the left of the slice target.
      exact hwmono (by
        change (a.1 + k.succ.1 : ℕ) ≤ b.1
        dsimp [M]
        omega)
    -- Each packaged slice interval is a smaller subpath of the full slice.
    simpa [v] using
      subpath_range_subset_of_subpath_range_subset γ hleft hmid hright hsub
  have hslice :
      Set.range (γ.subpath (s 0) (s (Fin.last M))) ⊆ O i := by
    -- The packaged slice has the same endpoints as the original ambient slice.
    simpa [hs0, hs1] using hsub
  have hcollapse :
      subdivision_morphism O hO hinter S γ
          (t := s)
          (u := v)
          hv =
        local_subpath_morphism O hO hinter S γ
          (s 0)
          (s (Fin.last M))
          i
          hslice := by
    -- Collapse the repackaged slice to one local segment morphism.
    exact
      subdivision_morphism_eq_local_subpath_morphism_of_range_subset
        (hO := hO)
        (hinter := hinter)
        (S := S)
        (γ := γ)
        (t := s)
        (u := v)
        (hu := hv)
        (hmono := hsmono)
        (hn := hM)
        (i := i)
        (hsub := hslice)
  have hlocal :
      local_subpath_morphism O hO hinter S γ
          (s 0)
          (s (Fin.last M))
          i
          hslice ≍
        local_subpath_morphism O hO hinter S γ
          (w a)
          (w b)
          i
          hsub := by
    -- Rewrite the packaged slice endpoints back to the original ones.
    exact
      local_subpath_morphism_heq_of_eq hO hinter S γ hs0 hs1 rfl
        (hsub := hslice)
        (hsub' := hsub)
  have hfinal :
      subdivision_morphism O hO hinter S γ
          (t := s)
          (u := v)
          hv ≍
        local_subpath_morphism O hO hinter S γ (w a) (w b) i hsub := by
    -- Compose the slice-collapse equality with the endpoint normalization.
    exact hcollapse.heq.trans hlocal
  exact ⟨M, s, hM, hs0, hs1, hsmono, v, hv, hfinal⟩

/-- A nondegenerate sigma-block of the shared tuple can be repackaged
as a subordinate subdivision whose composite is the explicit local morphism attached to that block.
-/
theorem exists_cutpoint_block_subdivision_eq_local_subpath_morphism
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y)
    {n N : ℕ}
    (t : Fin (n + 1) → I)
    (w : Fin (N + 1) → I)
    (hn : n ≠ 0)
    (u : Fin n → TopologicalSpace.IsOpenCover.Index O)
    (hu : ∀ k : Fin n, Set.range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ O (u k))
    (sigma : Fin (n + 1) → Fin (N + 1))
    (hsigmaeq : ∀ j : Fin (n + 1), w (sigma j) = t j)
    (hwmono : Monotone w)
    (j : Fin n)
    (hstrict : sigma j.castSucc < sigma j.succ) :
    ∃ M : ℕ,
      ∃ s : Fin (M + 1) → I,
        ∃ _hM : M ≠ 0,
          ∃ _hs0 : s 0 = t j.castSucc,
            ∃ _hs1 : s (Fin.last M) = t j.succ,
              ∃ _hsmono : Monotone s,
                ∃ v : Fin M → TopologicalSpace.IsOpenCover.Index O,
                  ∃ hv :
                    ∀ k : Fin M,
                      Set.range (γ.subpath (s k.castSucc) (s k.succ)) ⊆ O (v k),
                    subdivision_morphism O hO hinter S γ
                        (t := s)
                        (u := v)
                        hv ≍
                      local_subpath_morphism O hO hinter S γ
                        (t j.castSucc)
                        (t j.succ)
                        (u j)
                        (hu j) := by
  let _ := hn
  have hblock_sub :
      Set.range (γ.subpath (w (sigma j.castSucc)) (w (sigma j.succ))) ⊆ O (u j) := by
    -- The whole sigma-block runs between the two explicit endpoints of interval `j`, so it stays
    -- in the same chosen cover member as that explicit interval.
    intro z hz
    rcases hz with ⟨s, rfl⟩
    exact
      (hu j) ⟨s, by
        rw [← hsigmaeq j.castSucc, ← hsigmaeq j.succ]⟩
  obtain ⟨M, s, hM, hs0w, hs1w, hsmono, v, hv, hslice⟩ :=
    exists_monotone_slice_subdivision_eq_local_subpath_morphism
      (hO := hO)
      (hinter := hinter)
      (S := S)
      (γ := γ)
      (w := w)
      (hwmono := hwmono)
      (a := sigma j.castSucc)
      (b := sigma j.succ)
      (hab := hstrict)
      (i := u j)
      (hsub := hblock_sub)
  have hs0 : s 0 = t j.castSucc := by
    -- Rewrite the packaged slice source through the explicit left cutpoint of block `j`.
    rw [hs0w, hsigmaeq j.castSucc]
  have hs1 : s (Fin.last M) = t j.succ := by
    -- Rewrite the packaged slice target through the explicit right cutpoint of block `j`.
    rw [hs1w, hsigmaeq j.succ]
  have hlocal :
      local_subpath_morphism O hO hinter S γ
          (w (sigma j.castSucc))
          (w (sigma j.succ))
          (u j)
          hblock_sub ≍
        local_subpath_morphism O hO hinter S γ
          (t j.castSucc)
          (t j.succ)
          (u j)
          (hu j) := by
    -- The sigma-block and the explicit block have the same endpoints, so their local morphisms
    -- differ only by the endpoint transports already recorded in `hsigmaeq`.
    exact
      local_subpath_morphism_heq_of_eq
        (hO := hO)
        (hinter := hinter)
        (S := S)
        (γ := γ)
        (a := w (sigma j.castSucc))
        (a' := t j.castSucc)
        (b := w (sigma j.succ))
        (b' := t j.succ)
        (i := u j)
        (i' := u j)
        (hsigmaeq j.castSucc)
        (hsigmaeq j.succ)
        rfl
        (hsub := hblock_sub)
        (hsub' := hu j)
  exact ⟨M, s, hM, hs0, hs1, hsmono, v, hv, hslice.trans hlocal⟩

/-- A literal terminal suffix of a monotone shared tuple can be
packaged as a subordinate subdivision whose composite is the single local morphism from the suffix
source to the global terminal point. -/
theorem terminal_suffix_subdivision_eq_local_subpath_morphism
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y)
    {N : ℕ}
    (w : Fin (N + 1) → I)
    (hwmono : Monotone w)
    (a : Fin (N + 1))
    (ha : a ≠ Fin.last N)
    (i : TopologicalSpace.IsOpenCover.Index O)
    (hsub : Set.range (γ.subpath (w a) (w (Fin.last N))) ⊆ O i) :
    ∃ M : ℕ,
      ∃ s : Fin (M + 1) → I,
        ∃ _hM : M ≠ 0,
          ∃ _hs0 : s 0 = w a,
            ∃ _hs1 : s (Fin.last M) = w (Fin.last N),
              ∃ _hsmono : Monotone s,
                ∃ _hsuffix :
                  ∀ q : Fin (M + 1),
                    ∃ hq : a.1 + q.1 < N + 1, s q = w ⟨a.1 + q.1, hq⟩,
                  ∃ v : Fin M → TopologicalSpace.IsOpenCover.Index O,
                    ∃ hv :
                      ∀ k : Fin M,
                        Set.range (γ.subpath (s k.castSucc) (s k.succ)) ⊆ O (v k),
                      subdivision_morphism O hO hinter S γ
                          (t := s)
                          (u := v)
                          hv ≍
                        local_subpath_morphism O hO hinter S γ
                          (w a)
                          (w (Fin.last N))
                          i
                          hsub := by
  let M := N - a.1
  let s : Fin (M + 1) → I := fun q ↦
    w ⟨a.1 + q.1, by
      have hq : q.1 < M + 1 := q.is_lt
      dsimp [M] at hq ⊢
      omega⟩
  let v : Fin M → TopologicalSpace.IsOpenCover.Index O := fun _ ↦ i
  have ha_lt : a.1 < N := by
    have hlt : a < Fin.last N := lt_of_le_of_ne (Fin.le_last a) (by simpa using ha)
    exact hlt
  have hM : M ≠ 0 := by
    dsimp [M]
    omega
  have hs0 : s 0 = w a := by
    -- The packaged terminal suffix starts at the designated shared breakpoint.
    simp [s, M]
  have hs1 : s (Fin.last M) = w (Fin.last N) := by
    -- The packaged terminal suffix ends at the final shared breakpoint.
    have hval : a.1 + (Fin.last M).1 = N := by
      dsimp [M]
      omega
    have hidx :
        (⟨a.1 + (Fin.last M).1, by
          dsimp [M]
          omega⟩ : Fin (N + 1)) = Fin.last N := by
      ext
      simpa [hval]
    simpa [s] using congrArg w hidx
  have hsmono : Monotone s := by
    -- The literal suffix inherits monotonicity from the ambient shared tuple.
    intro p q hpq
    exact hwmono (by
      change a.1 + p.1 ≤ a.1 + q.1
      omega)
  have hsuffix :
      ∀ q : Fin (M + 1),
        ∃ hq : a.1 + q.1 < N + 1, s q = w ⟨a.1 + q.1, hq⟩ := by
    intro q
    refine ⟨by
      dsimp [M]
      omega, ?_⟩
    rfl
  have hsuffix_sub :
      Set.range (γ.subpath (s 0) (s (Fin.last M))) ⊆ O i := by
    -- Rewriting the packaged suffix endpoints recovers the original terminal suffix range
    -- inclusion.
    simpa [hs0, hs1] using hsub
  have hv :
      ∀ k : Fin M,
        Set.range (γ.subpath (s k.castSucc) (s k.succ)) ⊆ O (v k) := by
    intro k
    have hleft : s 0 ≤ s k.castSucc := by
      exact hsmono (by
        change (0 : ℕ) ≤ k.castSucc.1
        exact Nat.zero_le _)
    have hmid : s k.castSucc ≤ s k.succ := by
      exact hsmono (Fin.castSucc_le_succ k)
    have hright : s k.succ ≤ s (Fin.last M) := by
      exact hsmono (Fin.le_last _)
    -- Each packaged suffix interval is a smaller subpath of the full terminal suffix.
    simpa [v] using
      subpath_range_subset_of_subpath_range_subset γ hleft hmid hright hsuffix_sub
  have hcollapse :
      subdivision_morphism O hO hinter S γ
          (t := s)
          (u := v)
          hv =
        local_subpath_morphism O hO hinter S γ
          (s 0)
          (s (Fin.last M))
          i
          hsuffix_sub := by
    -- A subdivision whose entire range lies in one open set collapses to the corresponding local
    -- morphism.
    exact
      subdivision_morphism_eq_local_subpath_morphism_of_range_subset
        (hO := hO)
        (hinter := hinter)
        (S := S)
        (γ := γ)
        (t := s)
        (u := v)
        (hu := hv)
        (hmono := hsmono)
        (hn := hM)
        (i := i)
        (hsub := hsuffix_sub)
  have hlocal :
      local_subpath_morphism O hO hinter S γ
          (s 0)
          (s (Fin.last M))
          i
          hsuffix_sub ≍
        local_subpath_morphism O hO hinter S γ
          (w a)
          (w (Fin.last N))
          i
          hsub := by
    -- Normalize the packaged suffix endpoints back to the original terminal suffix endpoints.
    exact
      local_subpath_morphism_heq_of_eq
        (hO := hO)
        (hinter := hinter)
        (S := S)
        (γ := γ)
        (a := s 0)
        (a' := w a)
        (b := s (Fin.last M))
        (b' := w (Fin.last N))
        (i := i)
        (i' := i)
        hs0
        hs1
        rfl
        (hsub := hsuffix_sub)
        (hsub' := hsub)
  exact ⟨M, s, hM, hs0, hs1, hsmono, hsuffix, v, hv, hcollapse.heq.trans hlocal⟩

/-- The chosen-subdivision composite of a constant path is the identity
of the chosen endpoint object. -/
theorem chosen_subdivision_morphism_refl
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    (x : X) :
    chosen_subdivision_morphism O hO hinter S (Path.refl x) =
      𝟙 (chosen_cover_object O hO S x) := by
  let i : TopologicalSpace.IsOpenCover.Index O := chosen_cover_index O hO x
  let x' : O i := ⟨x, mem_chosen_cover_index O hO x⟩
  have hcover :=
    chosen_subdivision_morphism_eq_cover_leg_map
      (hO := hO)
      (hinter := hinter)
      (S := S)
      (i := i)
      (x := x')
      (y := x')
      (γ := Path.refl x')
  -- The ambient image of the constant subtype path is just `Path.refl x`, and the induced local
  -- path class is the identity.
  calc
    chosen_subdivision_morphism O hO hinter S (Path.refl x) =
        chosen_subdivision_morphism O hO hinter S
          ((Path.refl x').map (show Continuous ((↑) : O i → X) by continuity)) := by
      rfl
    _ =
        eqToHom (chosen_cover_object_eq_of_mem hO hinter S (i := i) (x := x')
          (show (x' : X) ∈ O i by exact x'.property)) ≫
          (S.ι.app i).map (FundamentalGroupoid.fromPath ⟦Path.refl x'⟧) ≫
        eqToHom (chosen_cover_object_eq_of_mem hO hinter S (i := i) (x := x')
          (show (x' : X) ∈ O i by exact x'.property)).symm := hcover
    _ = 𝟙 (chosen_cover_object O hO S x) := by
      have hmap_id :
          (S.ι.app i).map (FundamentalGroupoid.fromPath ⟦Path.refl x'⟧) =
            𝟙 ((S.ι.app i).obj (FundamentalGroupoid.mk x')) := by
        have hpath_id :
            FundamentalGroupoid.fromPath ⟦Path.refl x'⟧ =
              𝟙 (FundamentalGroupoid.mk x') := by
          simpa using (FundamentalGroupoid.id_eq_path_refl (FundamentalGroupoid.mk x')).symm
        erw [hpath_id]
        exact (S.ι.app i).map_id (FundamentalGroupoid.mk x')
      simp [hmap_id, chosen_cover_object, i, x']
