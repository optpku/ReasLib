/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ze Yuan, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicTopology.VanKampen.SubdivisionIndependence
public import ReasLib.AlgebraicTopology.VanKampen.Concatenation

/-!
# The van Kampen theorem for fundamental groupoids

For an open cover by path-connected sets that is closed under intersections
of nonempty finite subfamilies, the fundamental groupoid of the space is the
colimit of the diagram of the fundamental groupoids of the cover members.

The factorization through the fundamental groupoid sends a path to the
composite of the images of its subpaths in cover members. Refining subdivisions
and subdividing the square of a homotopy shows that the composite depends only
on the path class. The factorization is uniquely determined by its restrictions
to the cover members.

## References

* J. Peter May, *A Concise Course in Algebraic Topology*, Section 2.7.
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

/-- A horizontal edge of a square cell subordinate to one cover member
still lands in that same cover member. -/
private theorem horizontal_edge_subset_of_square_cell_subset
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (f : C(I × I, X))
    {a b c d : I} (hab : a ≤ b) {s : I} (hs : s ∈ Set.Icc c d)
    {i : TopologicalSpace.IsOpenCover.Index O}
    (hcell : Set.Icc a b ×ˢ Set.Icc c d ⊆ f ⁻¹' (O i : Set X)) :
    Set.range (fun t : I ↦ f (Set.Icc.convexComb a b t, s)) ⊆ O i := by
  -- Every horizontal edge point stays in the rectangle because convex combinations stay in the
  -- interval `[a, b]` and the fixed vertical coordinate already lies in `[c, d]`.
  intro z hz
  rcases hz with ⟨t, rfl⟩
  refine hcell ?_
  exact ⟨⟨Set.Icc.le_convexComb hab t, Set.Icc.convexComb_le hab t⟩, hs⟩

/-- A vertical edge of a square cell subordinate to one cover member
still lands in that same cover member. -/
private theorem vertical_edge_subset_of_square_cell_subset
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (f : C(I × I, X))
    {a b c d : I} {t : I} (ht : t ∈ Set.Icc a b) (hcd : c ≤ d)
    {i : TopologicalSpace.IsOpenCover.Index O}
    (hcell : Set.Icc a b ×ˢ Set.Icc c d ⊆ f ⁻¹' (O i : Set X)) :
    Set.range (fun s : I ↦ f (t, Set.Icc.convexComb c d s)) ⊆ O i := by
  -- The same interval argument applies after swapping the horizontal and vertical roles.
  intro z hz
  rcases hz with ⟨s, rfl⟩
  refine hcell ?_
  exact ⟨ht, ⟨Set.Icc.le_convexComb hcd s, Set.Icc.convexComb_le hcd s⟩⟩

/-- A pointwise constant subpath contributes only the endpoint transport
forced by its constant value. -/
theorem local_subpath_morphism_eq_eqToHom_of_constant_subpath
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y)
    (a b c : I)
    (i : TopologicalSpace.IsOpenCover.Index O)
    (hsub : Set.range (γ.subpath a b) ⊆ O i)
    (hconst : ∀ s : I, γ.subpath a b s = γ c) :
    local_subpath_morphism O hO hinter S γ a b i hsub =
      eqToHom (congrArg (fun z : X ↦ chosen_cover_object O hO S z) (show γ a = γ c from by simpa using hconst 0)) ≫
        eqToHom
          (congrArg (fun z : X ↦ chosen_cover_object O hO S z) (show γ b = γ c from by simpa using hconst 1)).symm := by
  have hmem : γ c ∈ O i := by
    -- Evaluate the constant subpath at any point to recover the ambient constant value.
    rw [← hconst 0]
    exact hsub ⟨0, rfl⟩
  have hsub_cc : Set.range (γ.subpath c c) ⊆ O i := by
    -- Once the constant value lies in `O i`, every point of the degenerate comparison subpath
    -- lies there as well.
    intro z hz
    rcases hz with ⟨s, rfl⟩
    simpa using hmem
  have hcompare :
      local_subpath_morphism O hO hinter S γ a b i hsub ≍
        local_subpath_morphism O hO hinter S γ c c i hsub_cc := by
    -- Replace the given constant subpath by the degenerate subpath at its common value.
    exact
      local_subpath_morphism_heq_of_subpath_eq
        (hO := hO)
        (hinter := hinter)
        (S := S)
        (γ := γ)
        (a := a)
        (b := b)
        (γ' := γ)
        (a' := c)
        (b' := c)
        (i := i)
        (hsub := hsub)
        (hsub' := hsub_cc)
        (fun s ↦ by
          calc
            γ.subpath a b s = γ c := hconst s
            _ = γ.subpath c c s := by simp)
  have hid :
      local_subpath_morphism O hO hinter S γ c c i hsub_cc =
        𝟙 (chosen_cover_object O hO S (γ c)) := by
    -- The degenerate comparison subpath is already the identity by the existing endpoint lemma.
    exact local_subpath_morphism_eq_id_of_eq_endpoints hO hinter S γ c i hsub_cc
  -- Convert the heterogeneous identification with the degenerate constant segment into the explicit
  -- endpoint transport between the original source and target objects.
  simpa [Category.assoc] using
    (CategoryTheory.conj_eqToHom_iff_heq
      (local_subpath_morphism O hO hinter S γ a b i hsub)
      (𝟙 (chosen_cover_object O hO S (γ c)))
      (congrArg (fun z : X ↦ chosen_cover_object O hO S z) (show γ a = γ c from by simpa using hconst 0))
      (congrArg (fun z : X ↦ chosen_cover_object O hO S z) (show γ b = γ c from by simpa using hconst 1))).2
      (hcompare.trans hid.heq)

/-- A subtype path in one cover member whose ambient image is a fixed
ambient subpath computes the corresponding `local_subpath_morphism`. -/
theorem chosen_subdivision_morphism_eq_local_subpath_of_subtype_path_eq
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y) (a b : I)
    {i : TopologicalSpace.IsOpenCover.Index O}
    (hsub : Set.range (γ.subpath a b) ⊆ O i)
    (η :
      Path
        (x := (⟨γ a, subpath_source_mem_of_range_subset γ a b hsub⟩ : O i))
        (y := (⟨γ b, subpath_target_mem_of_range_subset γ a b hsub⟩ : O i)))
    (hη :
      ∀ s : I,
        ((η.map (show Continuous ((↑) : O i → X) by continuity)) s) = γ.subpath a b s) :
    chosen_subdivision_morphism O hO hinter S
        (η.map (show Continuous ((↑) : O i → X) by continuity)) =
      local_subpath_morphism O hO hinter S γ a b i hsub := by
  have hlift :
      η = lift_subpath_to_open O γ a b i hsub := by
    -- The subtype-valued path is determined by its ambient image, so pointwise agreement with the
    -- lifted ambient subpath identifies it with `lift_subpath_to_open`.
    apply Path.ext
    funext s
    apply Subtype.ext
    calc
      (((η.map (show Continuous ((↑) : O i → X) by continuity)) s) : X) = γ.subpath a b s := by
        exact hη s
      _ = ((lift_subpath_to_open O γ a b i hsub) s : X) := by
        symm
        simpa using lift_subpath_to_open_apply O γ a b s i hsub
  -- First rewrite the chosen-subdivision composite to the cocone leg on the local subtype path.
  calc
    chosen_subdivision_morphism O hO hinter S
        (η.map (show Continuous ((↑) : O i → X) by continuity)) =
      eqToHom (chosen_cover_object_eq_of_mem hO hinter S
          (i := i) (x := γ a) (subpath_source_mem_of_range_subset γ a b hsub)) ≫
        (S.ι.app i).map (FundamentalGroupoid.fromPath ⟦η⟧) ≫
      eqToHom (chosen_cover_object_eq_of_mem hO hinter S
          (i := i) (x := γ b) (subpath_target_mem_of_range_subset γ a b hsub)).symm := by
      -- This is the one-open normalization already proved for subtype-valued paths.
      simpa using
        chosen_subdivision_morphism_eq_cover_leg_map
          (hO := hO)
          (hinter := hinter)
          (S := S)
          (i := i)
          (x := (⟨γ a, subpath_source_mem_of_range_subset γ a b hsub⟩ : O i))
          (y := (⟨γ b, subpath_target_mem_of_range_subset γ a b hsub⟩ : O i))
          (γ := η)
    _ =
      eqToHom (chosen_cover_object_eq_of_mem hO hinter S
          (i := i) (x := γ a) (subpath_source_mem_of_range_subset γ a b hsub)) ≫
        (S.ι.app i).map (FundamentalGroupoid.fromPath ⟦lift_subpath_to_open O γ a b i hsub⟧) ≫
      eqToHom (chosen_cover_object_eq_of_mem hO hinter S
          (i := i) (x := γ b) (subpath_target_mem_of_range_subset γ a b hsub)).symm := by
      -- Replacing `η` by the literal lifted subpath changes neither endpoints nor local path class.
      simp [hlift]
    _ = local_subpath_morphism O hO hinter S γ a b i hsub := rfl

/-- The lower horizontal edge of the unit square. -/
private noncomputable def unit_square_bottom_path :
    Path ((0 : I), (0 : I)) ((1 : I), (0 : I)) :=
  Path.mk ((ContinuousMap.id I).prodMk (ContinuousMap.const I (0 : I))) rfl rfl

/-- The right vertical edge of the unit square. -/
private noncomputable def unit_square_right_path :
    Path ((1 : I), (0 : I)) ((1 : I), (1 : I)) :=
  Path.mk ((ContinuousMap.const I (1 : I)).prodMk (ContinuousMap.id I)) rfl rfl

/-- The left vertical edge of the unit square. -/
private noncomputable def unit_square_left_path :
    Path ((0 : I), (0 : I)) ((0 : I), (1 : I)) :=
  Path.mk ((ContinuousMap.const I (0 : I)).prodMk (ContinuousMap.id I)) rfl rfl

/-- The upper horizontal edge of the unit square. -/
private noncomputable def unit_square_top_path :
    Path ((0 : I), (1 : I)) ((1 : I), (1 : I)) :=
  Path.mk ((ContinuousMap.id I).prodMk (ContinuousMap.const I (1 : I))) rfl rfl

/-- The two L-shaped boundary paths of the unit square are homotopic
rel endpoints. -/
private theorem unit_square_boundary_paths_homotopic :
    (Path.trans unit_square_bottom_path unit_square_right_path).Homotopic
      (Path.trans unit_square_left_path unit_square_top_path) := by
  let pBottom := unit_square_bottom_path
  let pRight := unit_square_right_path
  let pLeft := unit_square_left_path
  let pTop := unit_square_top_path
  change (Path.trans pBottom pRight).Homotopic (Path.trans pLeft pTop)
  let pBR : Path ((0 : I), (0 : I)) ((1 : I), (1 : I)) := Path.trans pBottom pRight
  let pLT : Path ((0 : I), (0 : I)) ((1 : I), (1 : I)) := Path.trans pLeft pTop
  refine ⟨{
    toFun := fun x : I × I ↦
      (Set.Icc.convexComb (pBR x.2).1 (pLT x.2).1 x.1,
        Set.Icc.convexComb (pBR x.2).2 (pLT x.2).2 x.1)
    continuous_toFun := by
      fun_prop
    map_zero_left := by
      intro s
      ext <;> simp [pBR, pLT, Path.trans_apply]
    map_one_left := by
      intro s
      ext <;> simp [pBR, pLT, Path.trans_apply]
    prop' := by
      intro t s hs
      rcases hs with rfl | rfl
      · ext <;> simp [pBR, pLT, Path.trans_apply]
      · have hpBR : pBR 1 = ((1 : I), (1 : I)) := by
          simp [pBR, pBottom, pRight]
        have hpLT : pLT 1 = ((1 : I), (1 : I)) := by
          simp [pLT, pLeft, pTop]
        ext <;> simp [hpBR, hpLT]
  }⟩

/-- A cover-subordinate rectangle lifts to a single cover member, and
its ambient image is the expected affine reparametrization of the original square map. -/
private theorem cell_map_boundary_paths_eq_lifted_edges
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (f : C(I × I, X))
    {a b c d : I}
    (hab : a ≤ b) (hcd : c ≤ d)
    {i : TopologicalSpace.IsOpenCover.Index O}
    (hcell : Set.Icc a b ×ˢ Set.Icc c d ⊆ f ⁻¹' (O i : Set X)) :
    ∃ cellMap : C(I × I, O i),
      ∀ x : I × I,
        ((cellMap x : O i) : X) =
          f (Set.Icc.convexComb a b x.1, Set.Icc.convexComb c d x.2) := by
  refine ⟨?_, ?_⟩
  · refine
      { toFun := fun x ↦
          ⟨f (Set.Icc.convexComb a b x.1, Set.Icc.convexComb c d x.2), ?_⟩
        continuous_toFun := ?_ }
    · exact
        hcell
          ⟨⟨Set.Icc.le_convexComb hab x.1, Set.Icc.convexComb_le hab x.1⟩,
            ⟨Set.Icc.le_convexComb hcd x.2, Set.Icc.convexComb_le hcd x.2⟩⟩
    · refine (f.continuous.comp ?_).subtype_mk ?_
      · continuity
  · intro x
    rfl

/-- After lifting one square cell into a single cover member, the four
mapped unit-square boundary paths recover the corresponding affine boundary edges of the original
square map in the ambient space. -/
private theorem cell_map_boundary_paths_eq_local_subpaths
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (f : C(I × I, X))
    {a b c d : I}
    (hab : a ≤ b) (hcd : c ≤ d)
    {i : TopologicalSpace.IsOpenCover.Index O}
    (hcell : Set.Icc a b ×ˢ Set.Icc c d ⊆ f ⁻¹' (O i : Set X)) :
    ∃ cellMap : C(I × I, O i),
      (∀ s : I,
        ((unit_square_bottom_path.map cellMap.continuous).map
            (show Continuous ((↑) : O i → X) by continuity) s) =
          f (Set.Icc.convexComb a b s, c)) ∧
      (∀ s : I,
        ((unit_square_right_path.map cellMap.continuous).map
            (show Continuous ((↑) : O i → X) by continuity) s) =
          f (b, Set.Icc.convexComb c d s)) ∧
      (∀ s : I,
        ((unit_square_left_path.map cellMap.continuous).map
            (show Continuous ((↑) : O i → X) by continuity) s) =
          f (a, Set.Icc.convexComb c d s)) ∧
      (∀ s : I,
        ((unit_square_top_path.map cellMap.continuous).map
            (show Continuous ((↑) : O i → X) by continuity) s) =
          f (Set.Icc.convexComb a b s, d)) := by
  have hincl : Continuous ((↑) : O i → X) := by
    continuity
  obtain ⟨cellMap, hcellMap⟩ :=
    cell_map_boundary_paths_eq_lifted_edges
      (O := O)
      f
      hab
      hcd
      (i := i)
      hcell
  refine ⟨cellMap, ?_⟩
  constructor
  · intro s
    -- The lower unit-square edge keeps the second coordinate fixed at `c`.
    simpa [unit_square_bottom_path] using hcellMap (s, (0 : I))
  constructor
  · intro s
    -- The right unit-square edge keeps the first coordinate fixed at `b`.
    simpa [unit_square_right_path] using hcellMap ((1 : I), s)
  constructor
  · intro s
    -- The left unit-square edge keeps the first coordinate fixed at `a`.
    simpa [unit_square_left_path] using hcellMap ((0 : I), s)
  · intro s
    -- The upper unit-square edge keeps the second coordinate fixed at `d`.
    simpa [unit_square_top_path] using hcellMap (s, (1 : I))

/-- If a subtype-valued path in one cover member has the same ambient
image as a prescribed ambient subpath, then its chosen subdivision computes the corresponding
local subpath morphism. -/
private theorem mapped_cell_edge_chosen_subdivision_eq_local_subpath
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y) (a b : I)
    {i : TopologicalSpace.IsOpenCover.Index O}
    (hsub : Set.range (γ.subpath a b) ⊆ O i)
    {x₀ y₀ : O i}
    (η : Path x₀ y₀)
    (hη :
      ∀ s : I,
        ((η.map (show Continuous ((↑) : O i → X) by continuity)) s) = γ.subpath a b s) :
    chosen_subdivision_morphism O hO hinter S
        (η.map (show Continuous ((↑) : O i → X) by continuity)) ≍
      local_subpath_morphism O hO hinter S γ a b i hsub := by
  have hs :
      x₀ = (⟨γ a, subpath_source_mem_of_range_subset γ a b hsub⟩ : O i) := by
    -- Evaluate the ambient path identity at the source parameter to align the subtype source.
    apply Subtype.ext
    simpa using hη 0
  have ht :
      y₀ = (⟨γ b, subpath_target_mem_of_range_subset γ a b hsub⟩ : O i) := by
    -- Evaluating at the target parameter gives the matching subtype endpoint on the right.
    apply Subtype.ext
    simpa using hη 1
  subst x₀
  subst y₀
  -- Once the subtype endpoints are normalized, the existing one-open local-subpath theorem
  -- applies directly to the mapped edge.
  exact
    (chosen_subdivision_morphism_eq_local_subpath_of_subtype_path_eq
      (hO := hO)
      (hinter := hinter)
      (S := S)
      (γ := γ)
      (a := a)
      (b := b)
      (i := i)
      (hsub := hsub)
      (η := η)
      hη).heq

/-- An interior horizontal slice of the homotopy grid yields the same
normalized subdivision morphism whether it is labelled from the strip below or from the strip
above. -/
private theorem horizontal_slice_relabel_eq
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X}
    {m : ℕ}
    (horizontalPath : I → Path x y)
    (t : Fin (m + 2) → I)
    (u : Fin (m + 1) → Fin (m + 1) → TopologicalSpace.IsOpenCover.Index O)
    (hcell_top :
      ∀ k l : Fin (m + 1),
        Set.range (((horizontalPath (t k.succ)).subpath (t l.castSucc) (t l.succ))) ⊆
          O (u k l))
    (hcell_bottom :
      ∀ k l : Fin (m + 1),
        Set.range (((horizontalPath (t k.castSucc)).subpath (t l.castSucc) (t l.succ))) ⊆
          O (u k l))
    (ht0 : t 0 = 0)
    (ht1 : t (Fin.last (m + 1)) = 1)
    (hx :
      ∀ k : Fin m,
        horizontalPath (t k.succ.castSucc) (t 0) = x)
    (hy :
      ∀ k : Fin m,
        horizontalPath (t k.succ.castSucc) (t (Fin.last (m + 1))) = y) :
    ∀ k : Fin m,
      normalized_subdivision_morphism O hO hinter S
          (horizontalPath (t k.succ.castSucc))
          t
          (fun l ↦ u k.castSucc l)
          (hcell_top k.castSucc)
          (hx k)
          (hy k) =
        normalized_subdivision_morphism O hO hinter S
          (horizontalPath (t k.succ.castSucc))
          t
          (fun l ↦ u k.succ l)
          (hcell_bottom k.succ)
          (hx k)
          (hy k) := by
  intro k
  let _ := ht0
  let _ := ht1
  -- The breakpoint tuple is fixed, so changing only the row labels does not affect the normalized
  -- subdivision morphism.
  exact
    normalized_subdivision_morphism_eq_of_same_points
      (hO := hO)
      (hinter := hinter)
      (S := S)
      (γ := horizontalPath (t k.succ.castSucc))
      (t := t)
      (u := fun l ↦ u k.castSucc l)
      (v := fun l ↦ u k.succ l)
      (hu := hcell_top k.castSucc)
      (hv := hcell_bottom k.succ)
      (hx := hx k)
      (hy := hy k)

/-- Endpoint-fixed homotopic paths induce the same chosen-subdivision
composite in the cocone target. -/
theorem chosen_subdivision_morphism_eq_of_homotopic
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} {γ γ' : Path x y}
    (hγ : Path.Homotopic γ γ') :
    chosen_subdivision_morphism O hO hinter S γ =
      chosen_subdivision_morphism O hO hinter S γ' := by
  rcases hγ with ⟨H⟩
  obtain ⟨n, t, ht0, ht1, htmono, u, hu⟩ :=
    square_subdivision_data_of_open_cover O hO H.toContinuousMap
  have hn : n ≠ 0 := by
    intro hzero
    subst hzero
    have h01 : (0 : I) = 1 := by
      simp [ht0] at ht1
    exact zero_ne_one h01
  rcases Nat.exists_eq_succ_of_ne_zero hn with ⟨m, rfl⟩
  let horizontalPath : (r : I) → Path x y := fun r ↦ H.eval r
  let verticalPath : (s : I) → Path (γ s) (γ' s) := fun s ↦
    Path.mk
      ⟨fun r : I ↦ H (r, s), by continuity⟩
      (by
        have hs := H.map_zero_left s
        simp )
      (by
        have hs := H.map_one_left s
        simp )
  have hcell_bottom :
      ∀ k l : Fin (m + 1),
        Set.range (((horizontalPath (t k.castSucc)).subpath (t l.castSucc) (t l.succ))) ⊆
          O (u k l) := by
    intro k l
    refine vertical_edge_subset_of_square_cell_subset H.toContinuousMap
      (a := t k.castSucc) (b := t k.succ) (c := t l.castSucc) (d := t l.succ)
      ?_ (htmono (Nat.le_succ _)) (i := u k l) (hu k l)
    exact ⟨le_rfl, htmono (Nat.le_succ _)⟩
  have hcell_top :
      ∀ k l : Fin (m + 1),
        Set.range (((horizontalPath (t k.succ)).subpath (t l.castSucc) (t l.succ))) ⊆
          O (u k l) := by
    intro k l
    refine vertical_edge_subset_of_square_cell_subset H.toContinuousMap
      (a := t k.castSucc) (b := t k.succ) (c := t l.castSucc) (d := t l.succ)
      ?_ (htmono (Nat.le_succ _)) (i := u k l) (hu k l)
    exact ⟨htmono (Nat.le_succ _), le_rfl⟩
  have hcell_left :
      ∀ k l : Fin (m + 1),
        Set.range (((verticalPath (t l.castSucc)).subpath (t k.castSucc) (t k.succ))) ⊆
          O (u k l) := by
    intro k l
    refine horizontal_edge_subset_of_square_cell_subset H.toContinuousMap
      (a := t k.castSucc) (b := t k.succ) (c := t l.castSucc) (d := t l.succ)
      (htmono (Nat.le_succ _)) ?_ (i := u k l) (hu k l)
    exact ⟨le_rfl, htmono (Nat.le_succ _)⟩
  have hcell_right :
      ∀ k l : Fin (m + 1),
        Set.range (((verticalPath (t l.succ)).subpath (t k.castSucc) (t k.succ))) ⊆
          O (u k l) := by
    intro k l
    refine horizontal_edge_subset_of_square_cell_subset H.toContinuousMap
      (a := t k.castSucc) (b := t k.succ) (c := t l.castSucc) (d := t l.succ)
      (htmono (Nat.le_succ _)) ?_ (i := u k l) (hu k l)
    exact ⟨htmono (Nat.le_succ _), le_rfl⟩
  have hrelabel :
      ∀ k : Fin m,
        normalized_subdivision_morphism O hO hinter S
            (horizontalPath (t k.succ.castSucc))
            t
            (fun l ↦ u k.castSucc l)
            (hcell_top k.castSucc)
            (by
              simp [horizontalPath, ht0])
            (by
              simp [horizontalPath, ht1]) =
          normalized_subdivision_morphism O hO hinter S
            (horizontalPath (t k.succ.castSucc))
            t
            (fun l ↦ u k.succ l)
            (hcell_bottom k.succ)
            (by
              simp [horizontalPath, ht0])
            (by
              simp [horizontalPath, ht1]) := by
    have hx_row :
        ∀ k : Fin m,
          horizontalPath (t k.succ.castSucc) (t 0) = x := by
      intro k
      -- Every horizontal slice starts at the left endpoint of the homotopy square.
      simp [horizontalPath, ht0]
    have hy_row :
        ∀ k : Fin m,
          horizontalPath (t k.succ.castSucc) (t (Fin.last (m + 1))) = y := by
      intro k
      -- Every horizontal slice ends at the right endpoint of the homotopy square.
      simp [horizontalPath, ht1]
    exact
      horizontal_slice_relabel_eq
        (hO := hO)
        (hinter := hinter)
        (S := S)
        (horizontalPath := horizontalPath)
        (t := t)
        (u := u)
        (hcell_top := hcell_top)
        (hcell_bottom := hcell_bottom)
        (ht0 := ht0)
        (ht1 := ht1)
        (hx := hx_row)
        (hy := hy_row)
  have hcell_boundary :
      ∀ k l : Fin (m + 1),
        local_subpath_morphism O hO hinter S
            (horizontalPath (t k.castSucc))
            (t l.castSucc)
            (t l.succ)
            (u k l)
            (hcell_bottom k l) ≫
          local_subpath_morphism O hO hinter S
            (verticalPath (t l.succ))
            (t k.castSucc)
            (t k.succ)
            (u k l)
            (hcell_right k l) =
        local_subpath_morphism O hO hinter S
            (verticalPath (t l.castSucc))
            (t k.castSucc)
            (t k.succ)
            (u k l)
            (hcell_left k l) ≫
          local_subpath_morphism O hO hinter S
            (horizontalPath (t k.succ))
            (t l.castSucc)
            (t l.succ)
            (u k l)
            (hcell_top k l) := by
    intro k l
    obtain ⟨cellMap, hbottomEdge, hrightEdge, hleftEdge, htopEdge⟩ :=
      cell_map_boundary_paths_eq_local_subpaths
        (O := O)
        H.toContinuousMap
        (a := t k.castSucc)
        (b := t k.succ)
        (c := t l.castSucc)
        (d := t l.succ)
        (htmono (Nat.le_succ _))
        (htmono (Nat.le_succ _))
        (i := u k l)
        (hu k l)
    have hincl : Continuous ((↑) : O (u k l) → X) := by
      continuity
    have hleft :
        chosen_subdivision_morphism O hO hinter S
            ((unit_square_left_path.map cellMap.continuous).map hincl) ≍
          local_subpath_morphism O hO hinter S
            (horizontalPath (t k.castSucc))
            (t l.castSucc)
            (t l.succ)
            (u k l)
            (hcell_bottom k l) := by
      -- The left unit-square edge is the left vertical side of the homotopy cell, namely the
      -- lower horizontal slice restricted to the current column interval.
      simpa [horizontalPath] using
        mapped_cell_edge_chosen_subdivision_eq_local_subpath
          (hO := hO)
          (hinter := hinter)
          (S := S)
          (γ := horizontalPath (t k.castSucc))
          (a := t l.castSucc)
          (b := t l.succ)
          (i := u k l)
          (hsub := hcell_bottom k l)
          (η := unit_square_left_path.map cellMap.continuous)
          hleftEdge
    have htop :
        chosen_subdivision_morphism O hO hinter S
            ((unit_square_top_path.map cellMap.continuous).map hincl) ≍
          local_subpath_morphism O hO hinter S
            (verticalPath (t l.succ))
            (t k.castSucc)
            (t k.succ)
            (u k l)
            (hcell_right k l) := by
      -- The upper unit-square edge is the vertical path over the terminal column breakpoint.
      simpa [verticalPath] using
        mapped_cell_edge_chosen_subdivision_eq_local_subpath
          (hO := hO)
          (hinter := hinter)
          (S := S)
          (γ := verticalPath (t l.succ))
          (a := t k.castSucc)
          (b := t k.succ)
          (i := u k l)
          (hsub := hcell_right k l)
          (η := unit_square_top_path.map cellMap.continuous)
          htopEdge
    have hbottom :
        chosen_subdivision_morphism O hO hinter S
            ((unit_square_bottom_path.map cellMap.continuous).map hincl) ≍
          local_subpath_morphism O hO hinter S
            (verticalPath (t l.castSucc))
            (t k.castSucc)
            (t k.succ)
            (u k l)
            (hcell_left k l) := by
      -- The lower unit-square edge is the vertical path over the initial column breakpoint.
      simpa [verticalPath] using
        mapped_cell_edge_chosen_subdivision_eq_local_subpath
          (hO := hO)
          (hinter := hinter)
          (S := S)
          (γ := verticalPath (t l.castSucc))
          (a := t k.castSucc)
          (b := t k.succ)
          (i := u k l)
          (hsub := hcell_left k l)
          (η := unit_square_bottom_path.map cellMap.continuous)
          hbottomEdge
    have hright :
        chosen_subdivision_morphism O hO hinter S
            ((unit_square_right_path.map cellMap.continuous).map hincl) ≍
          local_subpath_morphism O hO hinter S
            (horizontalPath (t k.succ))
            (t l.castSucc)
            (t l.succ)
            (u k l)
            (hcell_top k l) := by
      -- The right unit-square edge is the upper horizontal slice restricted to the same column.
      simpa [horizontalPath] using
        mapped_cell_edge_chosen_subdivision_eq_local_subpath
          (hO := hO)
          (hinter := hinter)
          (S := S)
          (γ := horizontalPath (t k.succ))
          (a := t l.castSucc)
          (b := t l.succ)
          (i := u k l)
          (hsub := hcell_top k l)
          (η := unit_square_right_path.map cellMap.continuous)
          hrightEdge
    have hleftTop :
        chosen_subdivision_morphism O hO hinter S
            (((unit_square_left_path.trans unit_square_top_path).map cellMap.continuous).map
              hincl) ≍
          local_subpath_morphism O hO hinter S
              (horizontalPath (t k.castSucc))
              (t l.castSucc)
              (t l.succ)
              (u k l)
              (hcell_bottom k l) ≫
            local_subpath_morphism O hO hinter S
              (verticalPath (t l.succ))
              (t k.castSucc)
              (t k.succ)
              (u k l)
              (hcell_right k l) := by
      have hcorner00 :
          chosen_cover_object O hO S ↑(cellMap (0, 0)) =
            chosen_cover_object O hO S ((horizontalPath (t k.castSucc)) (t l.castSucc)) := by
        -- The lower-left corner of the lifted cell is the source of the left edge.
        exact
          congrArg (fun z : X ↦ chosen_cover_object O hO S z)
            (by
              calc
                ((cellMap (0, 0) : O (u k l)) : X) =
                    ((unit_square_left_path.map cellMap.continuous).map hincl) 0 := by
                      rfl
                _ = (horizontalPath (t k.castSucc)) (t l.castSucc) := by
                      simpa [horizontalPath] using hleftEdge 0)
      have hcorner01 :
          chosen_cover_object O hO S ↑(cellMap (0, 1)) =
            chosen_cover_object O hO S ((horizontalPath (t k.castSucc)) (t l.succ)) := by
        -- The upper-left corner is the target of the left edge.
        exact
          congrArg (fun z : X ↦ chosen_cover_object O hO S z)
            (by
              calc
                ((cellMap (0, 1) : O (u k l)) : X) =
                    ((unit_square_left_path.map cellMap.continuous).map hincl) 1 := by
                      rfl
                _ = (horizontalPath (t k.castSucc)) (t l.succ) := by
                      simpa [horizontalPath] using hleftEdge 1)
      have hcorner11 :
          chosen_cover_object O hO S ↑(cellMap (1, 1)) =
            chosen_cover_object O hO S ((verticalPath (t l.succ)) (t k.succ)) := by
        -- The upper-right corner is the target of the top edge.
        exact
          congrArg (fun z : X ↦ chosen_cover_object O hO S z)
            (by
              calc
                ((cellMap (1, 1) : O (u k l)) : X) =
                    ((unit_square_top_path.map cellMap.continuous).map hincl) 1 := by
                      rfl
                _ = (verticalPath (t l.succ)) (t k.succ) := by
                      simpa [verticalPath] using htopEdge 1)
      have htrans :
          chosen_subdivision_morphism O hO hinter S
              (((unit_square_left_path.trans unit_square_top_path).map cellMap.continuous).map
                hincl) ≍
            chosen_subdivision_morphism O hO hinter S
                ((unit_square_left_path.map cellMap.continuous).map hincl) ≫
              chosen_subdivision_morphism O hO hinter S
                ((unit_square_top_path.map cellMap.continuous).map hincl) := by
        -- Split the left-then-top boundary path inside the single cover member of the cell.
        simpa [Path.map_trans] using
          (chosen_subdivision_morphism_trans_in_cover
            (hO := hO)
            (hinter := hinter)
            (S := S)
            (i := u k l)
            (γ := unit_square_left_path.map cellMap.continuous)
            (δ := unit_square_top_path.map cellMap.continuous)).heq
      exact
        htrans.trans
          (CategoryTheory.heq_comp hcorner00 hcorner01 hcorner11 hleft htop)
    have hbottomRight :
        chosen_subdivision_morphism O hO hinter S
            (((unit_square_bottom_path.trans unit_square_right_path).map cellMap.continuous).map
              hincl) ≍
          local_subpath_morphism O hO hinter S
              (verticalPath (t l.castSucc))
              (t k.castSucc)
              (t k.succ)
              (u k l)
              (hcell_left k l) ≫
            local_subpath_morphism O hO hinter S
              (horizontalPath (t k.succ))
              (t l.castSucc)
              (t l.succ)
              (u k l)
              (hcell_top k l) := by
      have hcorner00 :
          chosen_cover_object O hO S ↑(cellMap (0, 0)) =
            chosen_cover_object O hO S ((verticalPath (t l.castSucc)) (t k.castSucc)) := by
        -- The lower-left corner is the source of the bottom edge.
        exact
          congrArg (fun z : X ↦ chosen_cover_object O hO S z)
            (by
              calc
                ((cellMap (0, 0) : O (u k l)) : X) =
                    ((unit_square_bottom_path.map cellMap.continuous).map hincl) 0 := by
                      rfl
                _ = (verticalPath (t l.castSucc)) (t k.castSucc) := by
                      simpa [verticalPath] using hbottomEdge 0)
      have hcorner10 :
          chosen_cover_object O hO S ↑(cellMap (1, 0)) =
            chosen_cover_object O hO S ((verticalPath (t l.castSucc)) (t k.succ)) := by
        -- The lower-right corner is the target of the bottom edge.
        exact
          congrArg (fun z : X ↦ chosen_cover_object O hO S z)
            (by
              calc
                ((cellMap (1, 0) : O (u k l)) : X) =
                    ((unit_square_bottom_path.map cellMap.continuous).map hincl) 1 := by
                      rfl
                _ = (verticalPath (t l.castSucc)) (t k.succ) := by
                      simpa [verticalPath] using hbottomEdge 1)
      have hcorner11 :
          chosen_cover_object O hO S ↑(cellMap (1, 1)) =
            chosen_cover_object O hO S ((horizontalPath (t k.succ)) (t l.succ)) := by
        -- The upper-right corner is the target of the right edge.
        exact
          congrArg (fun z : X ↦ chosen_cover_object O hO S z)
            (by
              calc
                ((cellMap (1, 1) : O (u k l)) : X) =
                    ((unit_square_right_path.map cellMap.continuous).map hincl) 1 := by
                      rfl
                _ = (horizontalPath (t k.succ)) (t l.succ) := by
                      simpa [horizontalPath] using hrightEdge 1)
      have htrans :
          chosen_subdivision_morphism O hO hinter S
              (((unit_square_bottom_path.trans unit_square_right_path).map
                  cellMap.continuous).map hincl) ≍
            chosen_subdivision_morphism O hO hinter S
                ((unit_square_bottom_path.map cellMap.continuous).map hincl) ≫
              chosen_subdivision_morphism O hO hinter S
                ((unit_square_right_path.map cellMap.continuous).map hincl) := by
        -- Split the bottom-then-right boundary path in the same way.
        simpa [Path.map_trans] using
          (chosen_subdivision_morphism_trans_in_cover
            (hO := hO)
            (hinter := hinter)
            (S := S)
            (i := u k l)
            (γ := unit_square_bottom_path.map cellMap.continuous)
            (δ := unit_square_right_path.map cellMap.continuous)).heq
      exact
        htrans.trans
          (CategoryTheory.heq_comp hcorner00 hcorner10 hcorner11 hbottom hright)
    have hboundary :
        chosen_subdivision_morphism O hO hinter S
            (((unit_square_left_path.trans unit_square_top_path).map cellMap.continuous).map
              hincl) =
          chosen_subdivision_morphism O hO hinter S
            (((unit_square_bottom_path.trans unit_square_right_path).map cellMap.continuous).map
              hincl) := by
      -- The two L-shaped boundary paths of the cell are homotopic rel endpoints inside the same
      -- cover member, so their chosen subdivisions agree.
      simpa [Path.map_trans] using
        chosen_subdivision_morphism_eq_of_homotopic_in_cover
          (hO := hO)
          (hinter := hinter)
          (S := S)
          (i := u k l)
          (γ := (unit_square_left_path.trans unit_square_top_path).map cellMap.continuous)
          (γ' := (unit_square_bottom_path.trans unit_square_right_path).map cellMap.continuous)
          ((unit_square_boundary_paths_homotopic.symm).map cellMap)
    -- The cell comparison is exactly the left/top versus bottom/right boundary equality after the
    -- four edge identifications.
    exact eq_of_heq <| hleftTop.symm.trans (hboundary.heq.trans hbottomRight)
  have hstrip_raw :
      ∀ k : Fin (m + 1),
        subdivision_morphism O hO hinter S
            (horizontalPath (t k.castSucc))
            (t := t)
            (u := fun l ↦ u k l)
            (hcell_bottom k) ≍
          subdivision_morphism O hO hinter S
            (horizontalPath (t k.succ))
            (t := t)
            (u := fun l ↦ u k l)
            (hcell_top k) := by
    intro k
    let bottomPrefix :=
      fun l : Fin (m + 1) ↦
        subdivision_morphism O hO hinter S
          (horizontalPath (t k.castSucc))
          (t := shared_tuple_prefix_points t l.succ)
          (u := shared_tuple_prefix_labels (fun q ↦ u k q) l.succ)
          (shared_tuple_prefix_subordinate
            (horizontalPath (t k.castSucc))
            t
            (fun q ↦ u k q)
            (hcell_bottom k)
            l.succ)
    let topPrefix :=
      fun l : Fin (m + 1) ↦
        subdivision_morphism O hO hinter S
          (horizontalPath (t k.succ))
          (t := shared_tuple_prefix_points t l.succ)
          (u := shared_tuple_prefix_labels (fun q ↦ u k q) l.succ)
          (shared_tuple_prefix_subordinate
            (horizontalPath (t k.succ))
            t
            (fun q ↦ u k q)
            (hcell_top k)
            l.succ)
    let leftOuter :
        chosen_cover_object O hO S ((horizontalPath (t k.castSucc)) (t 0)) ⟶
          chosen_cover_object O hO S ((horizontalPath (t k.succ)) (t 0)) :=
      local_subpath_morphism O hO hinter S
        (verticalPath (t 0))
        (t k.castSucc)
        (t k.succ)
        (u k 0)
        (hcell_left k 0)
    have hprefix_balance :
        ∀ l : Fin (m + 1),
          bottomPrefix l ≫
              local_subpath_morphism O hO hinter S
                (verticalPath (t l.succ))
                (t k.castSucc)
                (t k.succ)
                (u k l)
                (hcell_right k l) =
            leftOuter ≫ topPrefix l := by
      -- The strip comparison is the source proof's row-prefix telescope: each new cell extends
      -- the previously balanced prefix by one more bottom/top segment and one interior vertical
      -- overlap that cancels.
      intro l
      refine Fin.induction ?_ ?_ l
      · -- The first prefix contains exactly one cell, so the strip invariant is the corresponding
        -- cell-boundary equality.
        simpa [bottomPrefix, topPrefix, leftOuter, shared_tuple_prefix_points,
          shared_tuple_prefix_labels, subdivision_morphism]
          using! hcell_boundary k 0
      · intro j ih
        have hbottom_decomp :
            bottomPrefix j.succ =
              bottomPrefix j.castSucc ≫
                local_subpath_morphism O hO hinter S
                  (horizontalPath (t k.castSucc))
                  (t j.succ.castSucc)
                  (t j.succ.succ)
                  (u k j.succ)
                  (hcell_bottom k j.succ) := by
          -- One recursive unfold of the longer literal bottom prefix isolates its new terminal
          -- bottom edge.
          exact subdivision_morphism_prefix_decomposition_at_cutpoint hO hinter S
            (horizontalPath (t k.castSucc)) t (fun q ↦ u k q) (hcell_bottom k) j.succ
        have htop_decomp :
            topPrefix j.succ =
              topPrefix j.castSucc ≫
                local_subpath_morphism O hO hinter S
                  (horizontalPath (t k.succ))
                  (t j.succ.castSucc)
                  (t j.succ.succ)
                  (u k j.succ)
                  (hcell_top k j.succ) := by
          -- The top prefix unfolds in the same way.
          exact subdivision_morphism_prefix_decomposition_at_cutpoint hO hinter S
            (horizontalPath (t k.succ)) t (fun q ↦ u k q) (hcell_top k) j.succ
        have hoverlap :
            local_subpath_morphism O hO hinter S
                (verticalPath (t j.castSucc.succ))
                (t k.castSucc)
                (t k.succ)
                (u k j.castSucc)
                (hcell_right k j.castSucc) =
              local_subpath_morphism O hO hinter S
                (verticalPath (t j.succ.castSucc))
                (t k.castSucc)
                (t k.succ)
                (u k j.succ)
                (hcell_left k j.succ) := by
          -- The interior vertical edge shared by adjacent cells is independent of which cell label
          -- is used to view it.
          simpa using
            local_subpath_morphism_eq_of_overlap
              hO
              hinter
              S
              (verticalPath (t j.succ.castSucc))
              (t k.castSucc)
              (t k.succ)
              (u k j.castSucc)
              (u k j.succ)
              (hcell_right k j.castSucc)
              (hcell_left k j.succ)
        -- Reassociate the longer bottom prefix, replace the interior shared vertical factor by the
        -- adjacent-cell view, and then insert the next cell-boundary equality.
        have hstep₁ :
            bottomPrefix j.succ ≫
                local_subpath_morphism O hO hinter S
                  (verticalPath (t j.succ.succ))
                  (t k.castSucc)
                  (t k.succ)
                  (u k j.succ)
                  (hcell_right k j.succ) =
              bottomPrefix j.castSucc ≫
                local_subpath_morphism O hO hinter S
                    (horizontalPath (t k.castSucc))
                    (t j.succ.castSucc)
                    (t j.succ.succ)
                    (u k j.succ)
                    (hcell_bottom k j.succ) ≫
                  local_subpath_morphism O hO hinter S
                    (verticalPath (t j.succ.succ))
                    (t k.castSucc)
                    (t k.succ)
                    (u k j.succ)
                    (hcell_right k j.succ) := by
          rw [hbottom_decomp]
          exact Category.assoc _ _ _
        have hstep₂ :
            bottomPrefix j.castSucc ≫
                local_subpath_morphism O hO hinter S
                    (horizontalPath (t k.castSucc))
                    (t j.succ.castSucc)
                    (t j.succ.succ)
                    (u k j.succ)
                    (hcell_bottom k j.succ) ≫
                  local_subpath_morphism O hO hinter S
                    (verticalPath (t j.succ.succ))
                    (t k.castSucc)
                    (t k.succ)
                    (u k j.succ)
                    (hcell_right k j.succ) =
              bottomPrefix j.castSucc ≫
                local_subpath_morphism O hO hinter S
                    (verticalPath (t j.succ.castSucc))
                    (t k.castSucc)
                    (t k.succ)
                    (u k j.succ)
                    (hcell_left k j.succ) ≫
                  local_subpath_morphism O hO hinter S
                    (horizontalPath (t k.succ))
                    (t j.succ.castSucc)
                    (t j.succ.succ)
                    (u k j.succ)
                    (hcell_top k j.succ) := by
          simpa [Category.assoc] using!
            congrArg
              (fun f ↦ bottomPrefix j.castSucc ≫ f)
              (hcell_boundary k j.succ)
        have hstep₃ :
            bottomPrefix j.castSucc ≫
                local_subpath_morphism O hO hinter S
                    (verticalPath (t j.succ.castSucc))
                    (t k.castSucc)
                    (t k.succ)
                    (u k j.succ)
                    (hcell_left k j.succ) ≫
                  local_subpath_morphism O hO hinter S
                    (horizontalPath (t k.succ))
                    (t j.succ.castSucc)
                    (t j.succ.succ)
                    (u k j.succ)
                    (hcell_top k j.succ) =
              bottomPrefix j.castSucc ≫
                local_subpath_morphism O hO hinter S
                    (verticalPath (t j.castSucc.succ))
                    (t k.castSucc)
                    (t k.succ)
                    (u k j.castSucc)
                    (hcell_right k j.castSucc) ≫
                  local_subpath_morphism O hO hinter S
                    (horizontalPath (t k.succ))
                    (t j.succ.castSucc)
                    (t j.succ.succ)
                    (u k j.succ)
                    (hcell_top k j.succ) := by
          simpa [Category.assoc] using!
            congrArg
              (fun f ↦
                bottomPrefix j.castSucc ≫
                  f ≫
                    local_subpath_morphism O hO hinter S
                      (horizontalPath (t k.succ))
                      (t j.succ.castSucc)
                      (t j.succ.succ)
                      (u k j.succ)
                      (hcell_top k j.succ))
              hoverlap.symm
        have hstep₄ :
            bottomPrefix j.castSucc ≫
                local_subpath_morphism O hO hinter S
                    (verticalPath (t j.castSucc.succ))
                    (t k.castSucc)
                    (t k.succ)
                    (u k j.castSucc)
                    (hcell_right k j.castSucc) ≫
                  local_subpath_morphism O hO hinter S
                    (horizontalPath (t k.succ))
                    (t j.succ.castSucc)
                    (t j.succ.succ)
                    (u k j.succ)
                    (hcell_top k j.succ) =
              leftOuter ≫
                topPrefix j.castSucc ≫
                  local_subpath_morphism O hO hinter S
                    (horizontalPath (t k.succ))
                    (t j.succ.castSucc)
                    (t j.succ.succ)
                    (u k j.succ)
                    (hcell_top k j.succ) := by
          have hstep₄raw :
              (bottomPrefix j.castSucc ≫
                  local_subpath_morphism O hO hinter S
                    (verticalPath (t j.castSucc.succ))
                    (t k.castSucc)
                    (t k.succ)
                    (u k j.castSucc)
                    (hcell_right k j.castSucc)) ≫
                local_subpath_morphism O hO hinter S
                  (horizontalPath (t k.succ))
                  (t j.succ.castSucc)
                  (t j.succ.succ)
                  (u k j.succ)
                  (hcell_top k j.succ) =
              (leftOuter ≫ topPrefix j.castSucc) ≫
                local_subpath_morphism O hO hinter S
                  (horizontalPath (t k.succ))
                  (t j.succ.castSucc)
                  (t j.succ.succ)
                  (u k j.succ)
                  (hcell_top k j.succ) := by
            exact
              congrArg
                (fun f ↦
                  f ≫
                    local_subpath_morphism O hO hinter S
                      (horizontalPath (t k.succ))
                      (t j.succ.castSucc)
                      (t j.succ.succ)
                      (u k j.succ)
                      (hcell_top k j.succ))
                ih
          exact (Category.assoc _ _ _).symm.trans (hstep₄raw.trans (Category.assoc _ _ _))
        have hstep₅ :
            leftOuter ≫
                topPrefix j.castSucc ≫
                  local_subpath_morphism O hO hinter S
                    (horizontalPath (t k.succ))
                    (t j.succ.castSucc)
                    (t j.succ.succ)
                    (u k j.succ)
                    (hcell_top k j.succ) =
              leftOuter ≫ topPrefix j.succ := by
          simpa [Category.assoc] using!
            congrArg (fun f ↦ leftOuter ≫ f) htop_decomp.symm
        exact hstep₁.trans (hstep₂.trans (hstep₃.trans (hstep₄.trans hstep₅)))
    have hterminal :
        subdivision_morphism O hO hinter S
            (horizontalPath (t k.castSucc))
            (t := t)
            (u := fun l ↦ u k l)
            (hcell_bottom k) ≫
          local_subpath_morphism O hO hinter S
            (verticalPath (t (Fin.last (m + 1))))
            (t k.castSucc)
            (t k.succ)
            (u k (Fin.last m))
            (hcell_right k (Fin.last m)) =
        leftOuter ≫
          subdivision_morphism O hO hinter S
            (horizontalPath (t k.succ))
            (t := t)
            (u := fun l ↦ u k l)
            (hcell_top k) := by
      have hbottom_last :
          bottomPrefix (Fin.last m) =
            subdivision_morphism O hO hinter S
              (horizontalPath (t k.castSucc))
              (t := t)
              (u := fun l ↦ u k l)
              (hcell_bottom k) := by
        -- Specializing the literal prefix at the terminal column recovers the whole bottom row.
        have hbottom_last_heq :
            bottomPrefix (Fin.last m) ≍
              subdivision_morphism O hO hinter S
                (horizontalPath (t k.castSucc))
                (t := t)
                (u := fun l ↦ u k l)
                (hcell_bottom k) := by
          simpa [bottomPrefix] using
            subdivision_morphism_prefix_last_heq_self
              (hO := hO)
              (hinter := hinter)
              (S := S)
              (γ := horizontalPath (t k.castSucc))
              (w := t)
              (v := fun l ↦ u k l)
              (hv := hcell_bottom k)
        exact eq_of_heq hbottom_last_heq
      have htop_last :
          topPrefix (Fin.last m) =
            subdivision_morphism O hO hinter S
              (horizontalPath (t k.succ))
              (t := t)
              (u := fun l ↦ u k l)
                (hcell_top k) := by
        -- The same terminal-prefix normalization holds for the top row.
        have htop_last_heq :
            topPrefix (Fin.last m) ≍
              subdivision_morphism O hO hinter S
                (horizontalPath (t k.succ))
                (t := t)
                (u := fun l ↦ u k l)
                (hcell_top k) := by
          simpa [topPrefix] using
            subdivision_morphism_prefix_last_heq_self
              (hO := hO)
              (hinter := hinter)
              (S := S)
              (γ := horizontalPath (t k.succ))
              (w := t)
              (v := fun l ↦ u k l)
              (hv := hcell_top k)
        exact eq_of_heq htop_last_heq
      simpa [hbottom_last, htop_last] using hprefix_balance (Fin.last m)
    have hleft_boundary :
        ∀ r : I, (verticalPath (t 0)) r = x := by
      -- The left side of the homotopy square is fixed at the common source point `x`.
      intro r
      have hr :=
        H.prop' r (t 0) (by
          left
          simp [ht0])
      calc
        (verticalPath (t 0)) r = γ (t 0) := by
          simpa [verticalPath] using hr
        _ = x := by
          simp [ht0]
    have hright_boundary :
        ∀ r : I, (verticalPath (t (Fin.last (m + 1)))) r = y := by
      -- The right side of the homotopy square is fixed at the common target point `y`.
      intro r
      have hr :=
        H.prop' r (t (Fin.last (m + 1))) (by
          right
          simpa using ht1)
      calc
        (verticalPath (t (Fin.last (m + 1)))) r = γ (t (Fin.last (m + 1))) := by
          simpa [verticalPath] using hr
        _ = y := by
          simp [ht1]
    have hleft_obj_eq :
        (verticalPath (t 0)) (t k.castSucc) = (verticalPath (t 0)) (t k.succ) := by
      calc
        (verticalPath (t 0)) (t k.castSucc) = x := hleft_boundary (t k.castSucc)
        _ = (verticalPath (t 0)) (t k.succ) := by
          symm
          exact hleft_boundary (t k.succ)
    have hright_obj_eq :
        (verticalPath (t (Fin.last (m + 1)))) (t k.castSucc) =
          (verticalPath (t (Fin.last (m + 1)))) (t k.succ) := by
      calc
        (verticalPath (t (Fin.last (m + 1)))) (t k.castSucc) = y := hright_boundary (t k.castSucc)
        _ = (verticalPath (t (Fin.last (m + 1)))) (t k.succ) := by
          symm
          exact hright_boundary (t k.succ)
    have hleft_const :
        leftOuter =
          eqToHom
              (congrArg (fun z : X ↦ chosen_cover_object O hO S z) hleft_obj_eq) := by
      have hconst :
          ∀ s : I,
            (verticalPath (t 0)).subpath (t k.castSucc) (t k.succ) s =
              (verticalPath (t 0)) 0 := by
        -- The left boundary of the homotopy square is fixed at the common source object.
        intro s
        calc
          (verticalPath (t 0)).subpath (t k.castSucc) (t k.succ) s = x := by
            simpa [Path.subpath] using hleft_boundary (Set.Icc.convexComb (t k.castSucc) (t k.succ) s)
          _ = (verticalPath (t 0)) 0 := by
            symm
            simpa using hleft_boundary 0
      have hleft_raw :=
        local_subpath_morphism_eq_eqToHom_of_constant_subpath
          (hO := hO)
          (hinter := hinter)
          (S := S)
          (γ := verticalPath (t 0))
          (a := t k.castSucc)
          (b := t k.succ)
          (c := 0)
          (i := u k 0)
          (hsub := hcell_left k 0)
          hconst
      simpa [leftOuter, hleft_obj_eq, Category.assoc] using! hleft_raw
    have hright_const :
        local_subpath_morphism O hO hinter S
            (verticalPath (t (Fin.last (m + 1))))
            (t k.castSucc)
            (t k.succ)
            (u k (Fin.last m))
            (hcell_right k (Fin.last m)) =
          eqToHom
              (congrArg (fun z : X ↦ chosen_cover_object O hO S z) hright_obj_eq) := by
      have hconst :
          ∀ s : I,
            (verticalPath (t (Fin.last (m + 1)))).subpath (t k.castSucc) (t k.succ) s =
              (verticalPath (t (Fin.last (m + 1)))) 0 := by
        -- The right boundary of the homotopy square is fixed at the common target object.
        intro s
        calc
          (verticalPath (t (Fin.last (m + 1)))).subpath (t k.castSucc) (t k.succ) s = y := by
            simpa [Path.subpath] using
              hright_boundary (Set.Icc.convexComb (t k.castSucc) (t k.succ) s)
          _ = (verticalPath (t (Fin.last (m + 1)))) 0 := by
            symm
            simpa using hright_boundary 0
      have hright_raw :=
        local_subpath_morphism_eq_eqToHom_of_constant_subpath
          (hO := hO)
          (hinter := hinter)
          (S := S)
          (γ := verticalPath (t (Fin.last (m + 1))))
          (a := t k.castSucc)
          (b := t k.succ)
          (c := 0)
          (i := u k (Fin.last m))
          (hsub := hcell_right k (Fin.last m))
          hconst
      simpa [hright_obj_eq, Category.assoc] using hright_raw
    -- After the strip telescope is specialized at the terminal column, the only remaining factors
    -- are the two constant outer vertical edges, so the result is exactly the endpoint transport
    -- conjugation form of the desired heterogeneous equality.
    have hconj :
        subdivision_morphism O hO hinter S
            (horizontalPath (t k.castSucc))
            (t := t)
            (u := fun l ↦ u k l)
            (hcell_bottom k) =
          (eqToHom
              (congrArg (fun z : X ↦ chosen_cover_object O hO S z) hleft_obj_eq) ≫
            subdivision_morphism O hO hinter S
              (horizontalPath (t k.succ))
              (t := t)
              (u := fun l ↦ u k l)
              (hcell_top k)) ≫
            eqToHom
              (congrArg (fun z : X ↦ chosen_cover_object O hO S z) hright_obj_eq).symm := by
      rw [hleft_const, hright_const] at hterminal
      exact
        (CategoryTheory.comp_eqToHom_iff
          (congrArg (fun z : X ↦ chosen_cover_object O hO S z) hright_obj_eq)
          (subdivision_morphism O hO hinter S
            (horizontalPath (t k.castSucc))
            (t := t)
            (u := fun l ↦ u k l)
            (hcell_bottom k))
          (eqToHom (congrArg (fun z : X ↦ chosen_cover_object O hO S z) hleft_obj_eq) ≫
            subdivision_morphism O hO hinter S
              (horizontalPath (t k.succ))
              (t := t)
              (u := fun l ↦ u k l)
              (hcell_top k))).mp hterminal
    exact
      (CategoryTheory.conj_eqToHom_iff_heq
        (subdivision_morphism O hO hinter S
          (horizontalPath (t k.castSucc))
          (t := t)
          (u := fun l ↦ u k l)
          (hcell_bottom k))
        (subdivision_morphism O hO hinter S
          (horizontalPath (t k.succ))
          (t := t)
          (u := fun l ↦ u k l)
          (hcell_top k))
        (congrArg (fun z : X ↦ chosen_cover_object O hO S z) hleft_obj_eq)
        (congrArg (fun z : X ↦ chosen_cover_object O hO S z) hright_obj_eq)).1
        (by
          erw [Category.assoc] at hconj
          exact hconj)
  have hbottom :
      chosen_subdivision_morphism O hO hinter S γ =
        normalized_subdivision_morphism O hO hinter S
          (horizontalPath (t 0))
          t
          (fun l ↦ u 0 l)
          (hcell_bottom 0)
          (by simp [horizontalPath, ht0])
          (by simp [horizontalPath, ht1]) := by
    -- Rewrite `γ` as the explicit bottom horizontal slice of the homotopy grid.
    simpa [horizontalPath, ht0] using
      (chosen_subdivision_morphism_eq_explicit_subdivision
        (hO := hO)
        (hinter := hinter)
        (S := S)
        (γ := horizontalPath (t 0))
        (t := t)
        (hn := hn)
        (ht0 := ht0)
        (ht1 := ht1)
        (hmono := htmono)
        (u := fun l ↦ u 0 l)
        (hu := hcell_bottom 0)
        (hx := by simp [horizontalPath, ht0])
        (hy := by simp [horizontalPath, ht1]))
  have hstrip :
      ∀ k : Fin (m + 1),
        normalized_subdivision_morphism O hO hinter S
            (horizontalPath (t k.castSucc))
            t
            (fun l ↦ u k l)
            (hcell_bottom k)
            (by simp [horizontalPath, ht0])
            (by simp [horizontalPath, ht1]) =
          normalized_subdivision_morphism O hO hinter S
            (horizontalPath (t k.succ))
            t
            (fun l ↦ u k l)
            (hcell_top k)
            (by simp [horizontalPath, ht0])
            (by simp [horizontalPath, ht1]) := by
    intro k
    -- Transport the raw strip comparison to the fixed endpoint objects `x` and `y`.
    have hleft_raw :
        normalized_subdivision_morphism O hO hinter S
            (horizontalPath (t k.castSucc))
            t
            (fun l ↦ u k l)
            (hcell_bottom k)
            (by simp [horizontalPath, ht0])
            (by simp [horizontalPath, ht1]) ≍
          subdivision_morphism O hO hinter S
            (horizontalPath (t k.castSucc))
            (t := t)
            (u := fun l ↦ u k l)
            (hcell_bottom k) := by
      exact
        (CategoryTheory.conj_eqToHom_iff_heq
          (normalized_subdivision_morphism O hO hinter S
            (horizontalPath (t k.castSucc))
            t
            (fun l ↦ u k l)
            (hcell_bottom k)
            (by simp [horizontalPath, ht0])
            (by simp [horizontalPath, ht1]))
          (subdivision_morphism O hO hinter S
            (horizontalPath (t k.castSucc))
            (t := t)
            (u := fun l ↦ u k l)
            (hcell_bottom k))
          (congrArg (fun z : X ↦ chosen_cover_object O hO S z)
            (by simp [horizontalPath, ht0])).symm
          (congrArg (fun z : X ↦ chosen_cover_object O hO S z)
            (by simp [horizontalPath, ht1])).symm).1
          rfl
    have hright_raw :
        normalized_subdivision_morphism O hO hinter S
            (horizontalPath (t k.succ))
            t
            (fun l ↦ u k l)
            (hcell_top k)
            (by simp [horizontalPath, ht0])
            (by simp [horizontalPath, ht1]) ≍
          subdivision_morphism O hO hinter S
            (horizontalPath (t k.succ))
            (t := t)
            (u := fun l ↦ u k l)
            (hcell_top k) := by
      exact
        (CategoryTheory.conj_eqToHom_iff_heq
          (normalized_subdivision_morphism O hO hinter S
            (horizontalPath (t k.succ))
            t
            (fun l ↦ u k l)
            (hcell_top k)
            (by simp [horizontalPath, ht0])
            (by simp [horizontalPath, ht1]))
          (subdivision_morphism O hO hinter S
            (horizontalPath (t k.succ))
            (t := t)
            (u := fun l ↦ u k l)
            (hcell_top k))
          (congrArg (fun z : X ↦ chosen_cover_object O hO S z)
            (by simp [horizontalPath, ht0])).symm
          (congrArg (fun z : X ↦ chosen_cover_object O hO S z)
            (by simp [horizontalPath, ht1])).symm).1
          rfl
    exact eq_of_heq ((hleft_raw.trans (hstrip_raw k)).trans hright_raw.symm)
  have htop :
      chosen_subdivision_morphism O hO hinter S γ' =
        normalized_subdivision_morphism O hO hinter S
          (horizontalPath (t (Fin.last (m + 1))))
          t
          (fun l ↦ u (Fin.last m) l)
          (hcell_top (Fin.last m))
          (by simp [horizontalPath, ht0])
          (by simp [horizontalPath, ht1]) := by
    -- Rewrite `γ'` as the explicit top horizontal slice of the homotopy grid.
    simpa [horizontalPath, ht1] using
      (chosen_subdivision_morphism_eq_explicit_subdivision
        (hO := hO)
        (hinter := hinter)
        (S := S)
        (γ := horizontalPath (t (Fin.last (m + 1))))
        (t := t)
        (hn := hn)
        (ht0 := ht0)
        (ht1 := ht1)
        (hmono := htmono)
        (u := fun l ↦ u (Fin.last m) l)
        (hu := hcell_top (Fin.last m))
        (hx := by simp [horizontalPath, ht0])
        (hy := by simp [horizontalPath, ht1]))
  have hrows :
      ∀ r : ℕ, ∀ hr : r ≤ m,
        chosen_subdivision_morphism O hO hinter S γ =
          normalized_subdivision_morphism O hO hinter S
            (horizontalPath (t ⟨r + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le hr)⟩))
            t
            (fun l ↦ u ⟨r, Nat.lt_succ_of_le hr⟩ l)
            (hcell_top ⟨r, Nat.lt_succ_of_le hr⟩)
            (by simp [horizontalPath, ht0])
            (by simp [horizontalPath, ht1]) := by
    intro r hr
    induction r with
    | zero =>
        -- The first strip compares the bottom row with the next horizontal slice.
        simpa using hbottom.trans (hstrip 0)
    | succ r ih =>
        have hr_le : r ≤ m := Nat.le_of_succ_le hr
        have hr_lt_m : r < m := by
          exact Nat.lt_of_succ_le hr
        -- Move from the current strip label to the next one on the shared intermediate row.
        calc
          chosen_subdivision_morphism O hO hinter S γ =
              normalized_subdivision_morphism O hO hinter S
                (horizontalPath (t ⟨r + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le hr_le)⟩))
                t
                (fun l ↦ u ⟨r, Nat.lt_succ_of_le hr_le⟩ l)
                (hcell_top ⟨r, Nat.lt_succ_of_le hr_le⟩)
                (by simp [horizontalPath, ht0])
                (by simp [horizontalPath, ht1]) := by
            exact ih hr_le
          _ =
              normalized_subdivision_morphism O hO hinter S
                (horizontalPath (t ⟨r + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le hr_le)⟩))
                t
                (fun l ↦ u ⟨r + 1, Nat.lt_succ_of_le hr⟩ l)
                (hcell_bottom ⟨r + 1, Nat.lt_succ_of_le hr⟩)
                (by simp [horizontalPath, ht0])
                (by simp [horizontalPath, ht1]) := by
            -- Relabel the shared row from the strip below to the strip above.
            simpa using hrelabel ⟨r, hr_lt_m⟩
          _ =
              normalized_subdivision_morphism O hO hinter S
                (horizontalPath (t ⟨r + 2, Nat.succ_lt_succ (Nat.lt_succ_of_le hr)⟩))
                t
                (fun l ↦ u ⟨r + 1, Nat.lt_succ_of_le hr⟩ l)
                (hcell_top ⟨r + 1, Nat.lt_succ_of_le hr⟩)
                (by simp [horizontalPath, ht0])
                (by simp [horizontalPath, ht1]) := by
            -- Then apply the strip comparison for the next cell row.
            simpa using hstrip ⟨r + 1, Nat.lt_succ_of_le hr⟩
  -- The bottom explicit subdivision reaches the top explicit subdivision after traversing all
  -- strips, and the top explicit subdivision is exactly `γ'`.
  simpa using (hrows m (Nat.le_refl m)).trans htop.symm

/-- The chosen-subdivision composite of a concatenation is the composite
of the chosen-subdivision composites of the two factors. -/
theorem chosen_subdivision_morphism_trans
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y z : X} (γ : Path x y) (δ : Path y z) :
    chosen_subdivision_morphism O hO hinter S (γ.trans δ) =
      chosen_subdivision_morphism O hO hinter S γ ≫
        chosen_subdivision_morphism O hO hinter S δ := by
  have hxγ : γ (chosen_subdivision_points O hO γ 0) = x := by
    -- The chosen subdivision of `γ` starts at the source of `γ`.
    simpa using chosen_subdivision_source_eq O hO γ
  have hyγ :
      γ
          (chosen_subdivision_points O hO γ
            (Fin.last (chosen_subdivision_length O hO γ))) = y := by
    -- The chosen subdivision of `γ` ends at the target of `γ`.
    simpa using chosen_subdivision_target_eq O hO γ
  have hyδ : δ (chosen_subdivision_points O hO δ 0) = y := by
    -- The chosen subdivision of `δ` starts at the common midpoint.
    simpa using chosen_subdivision_source_eq O hO δ
  have hzδ :
      δ
          (chosen_subdivision_points O hO δ
            (Fin.last (chosen_subdivision_length O hO δ))) = z := by
    -- The chosen subdivision of `δ` ends at the target of `δ`.
    simpa using chosen_subdivision_target_eq O hO δ
  obtain ⟨N, s, hN, hs0, hs1, hsmono, v, hv, hsx, hsz, hglue⟩ :=
    subdivision_morphism_trans_of_concatenated_subdivisions
      (hO := hO)
      (hinter := hinter)
      (S := S)
      (γ := γ)
      (δ := δ)
      (t := chosen_subdivision_points O hO γ)
      (hn := chosen_subdivision_length_ne_zero O hO γ)
      (ht0 := chosen_subdivision_points_zero O hO γ)
      (ht1 := chosen_subdivision_points_last O hO γ)
      (htmono := chosen_subdivision_points_monotone O hO γ)
      (u := chosen_subdivision_labels O hO γ)
      (hu := chosen_subdivision_subordinate O hO γ)
      (hx := hxγ)
      (hy := hyγ)
      (t' := chosen_subdivision_points O hO δ)
      (hm := chosen_subdivision_length_ne_zero O hO δ)
      (ht'0 := chosen_subdivision_points_zero O hO δ)
      (ht'1 := chosen_subdivision_points_last O hO δ)
      (ht'mono := chosen_subdivision_points_monotone O hO δ)
      (u' := chosen_subdivision_labels O hO δ)
      (hu' := chosen_subdivision_subordinate O hO δ)
      (hy' := hyδ)
      (hz := hzδ)
  calc
    chosen_subdivision_morphism O hO hinter S (γ.trans δ) =
      normalized_subdivision_morphism O hO hinter S (γ.trans δ) s v hv hsx hsz := by
        exact
          chosen_subdivision_morphism_eq_explicit_subdivision
            (hO := hO)
            (hinter := hinter)
            (S := S)
            (γ := γ.trans δ)
            (t := s)
            (hn := hN)
            (ht0 := hs0)
            (ht1 := hs1)
            (hmono := hsmono)
            (u := v)
            (hu := hv)
            (hx := hsx)
            (hy := hsz)
    _ =
      normalized_subdivision_morphism O hO hinter S γ
          (chosen_subdivision_points O hO γ)
          (chosen_subdivision_labels O hO γ)
          (chosen_subdivision_subordinate O hO γ)
          hxγ
          hyγ ≫
        normalized_subdivision_morphism O hO hinter S δ
          (chosen_subdivision_points O hO δ)
          (chosen_subdivision_labels O hO δ)
          (chosen_subdivision_subordinate O hO δ)
          hyδ
          hzδ := hglue
    _ =
      chosen_subdivision_morphism O hO hinter S γ ≫
        chosen_subdivision_morphism O hO hinter S δ := by
      -- For the chosen subdivisions of `γ` and `δ`, the normalized explicit model is literally the
      -- defining expression of `chosen_subdivision_morphism`.
      rfl

/-- Any functor factoring the canonical cover cocone must send a point
of `Π(X)` to the object obtained by evaluating the corresponding cocone leg on a chosen containing
cover member. -/
theorem factorization_obj_eq_chosen_cover_object
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (hO : TopologicalSpace.IsOpenCover O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    (d : (fundamental_groupoid_cover_cocone O).pt ⟶ S.pt)
    (hd : ∀ i, (fundamental_groupoid_cover_cocone O).ι.app i ≫ d = S.ι.app i)
    (x : πₓ (TopCat.of X)) :
    d.obj x = chosen_cover_object O hO S x.as := by
  let i := chosen_cover_index O hO x.as
  -- Evaluate the factorization identity at the chosen cover object containing `x`.
  have hobj := Functor.congr_obj (hd i) ⟨x.as, mem_chosen_cover_index O hO x.as⟩
  exact hobj

/-- On a path segment whose image lies in one cover member, any
factorization through the canonical cocone agrees with the corresponding local segment morphism. -/
theorem factorization_map_eq_local_subpath_morphism
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    (d : (fundamental_groupoid_cover_cocone O).pt ⟶ S.pt)
    (hd : ∀ i, (fundamental_groupoid_cover_cocone O).ι.app i ≫ d = S.ι.app i)
    {x y : X} (γ : Path x y) (a b : I)
    (i : TopologicalSpace.IsOpenCover.Index O)
    (hsub : Set.range (γ.subpath a b) ⊆ O i) :
    d.map (FundamentalGroupoid.fromPath ⟦γ.subpath a b⟧) ≍
      local_subpath_morphism O hO hinter S γ a b i hsub := by
  let p := FundamentalGroupoid.fromPath ⟦lift_subpath_to_open O γ a b i hsub⟧
  -- Evaluate the factorization identity on the lifted local path inside `O i`, then convert the
  -- resulting conjugation formula into a heterogeneous equality with the raw functor image.
  have hmap := Functor.congr_hom (hd i) p
  have hraw :
      d.map (FundamentalGroupoid.fromPath ⟦γ.subpath a b⟧) ≍
        (S.ι.app i).map p := by
    exact
    (CategoryTheory.conj_eqToHom_iff_heq
      (d.map (FundamentalGroupoid.fromPath ⟦γ.subpath a b⟧))
      ((S.ι.app i).map p)
      (Functor.congr_obj (hd i)
        (FundamentalGroupoid.mk ⟨γ a, subpath_source_mem_of_range_subset γ a b hsub⟩))
        (Functor.congr_obj (hd i)
          (FundamentalGroupoid.mk ⟨γ b, subpath_target_mem_of_range_subset γ a b hsub⟩))).1
      (by
        exact hmap)
  -- Compare the raw image with the canonical local morphism by removing the endpoint transports on
  -- the cocone side as well.
  exact hraw.trans (local_subpath_morphism_heq_functor_map hO hinter S γ a b i hsub).symm

/-- Splitting an ambient path at an intermediate parameter gives the same
morphism in the fundamental groupoid as traversing the two resulting subpaths in succession. -/
theorem fromPath_subpath_split
    {x y : X} (γ : Path x y) (a c b : I) :
    FundamentalGroupoid.fromPath ⟦γ.subpath a c⟧ ≫
        FundamentalGroupoid.fromPath ⟦γ.subpath c b⟧ =
      FundamentalGroupoid.fromPath ⟦γ.subpath a b⟧ := by
  -- Convert composition in `Π(X)` into path concatenation, then use the standard subpath
  -- concatenation homotopy.
  rw [FundamentalGroupoid.comp_eq]
  simpa [FundamentalGroupoid.fromPath, ← Path.Homotopic.Quotient.mk_trans] using
    (FundamentalGroupoid.fromPath_eq_iff_homotopic
      ((γ.subpath a c).trans (γ.subpath c b))
      (γ.subpath a b)).2
      ⟨Path.Homotopy.subpathTransSubpath γ a c b⟩

/-- Once a subordinate subdivision is fixed, any factorization through
the canonical cover cocone sends the corresponding path class to the recursive subdivision
composite in the cocone target. -/
theorem factorization_map_eq_subdivision_morphism
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    (d : (fundamental_groupoid_cover_cocone O).pt ⟶ S.pt)
    (hd : ∀ i, (fundamental_groupoid_cover_cocone O).ι.app i ≫ d = S.ι.app i)
    {x y : X} (γ : Path x y)
    {n : ℕ}
    (t : Fin (n + 1) → I)
    (u : Fin n → TopologicalSpace.IsOpenCover.Index O)
    (hu : ∀ k : Fin n, Set.range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ O (u k)) :
    d.map (FundamentalGroupoid.fromPath ⟦γ.subpath (t 0) (t (Fin.last n))⟧) ≍
      subdivision_morphism O hO hinter S γ
        (t := t)
        (u := u)
        hu := by
  induction n with
  | zero =>
      -- With a single subdivision point, the path segment is constant, so both sides are the
      -- identity morphism.
      have hself : γ.subpath (t 0) (t (Fin.last 0)) = Path.refl (γ (t 0)) := by
        simp
      have hx :
          d.obj (FundamentalGroupoid.mk (γ (t 0))) =
            chosen_cover_object O hO S (γ (t 0)) :=
        factorization_obj_eq_chosen_cover_object O hO S d hd (FundamentalGroupoid.mk (γ (t 0)))
      have hid :
          𝟙 (d.obj (FundamentalGroupoid.mk (γ (t 0)))) ≍
            𝟙 (chosen_cover_object O hO S (γ (t 0))) := by
        exact
          (CategoryTheory.eqToHom_heq_id_dom
            (d.obj (FundamentalGroupoid.mk (γ (t 0))))
            (chosen_cover_object O hO S (γ (t 0))) hx).symm.trans
          (CategoryTheory.eqToHom_heq_id_cod
            (d.obj (FundamentalGroupoid.mk (γ (t 0))))
            (chosen_cover_object O hO S (γ (t 0))) hx)
      have hrefl :
          FundamentalGroupoid.fromPath ⟦γ.subpath (t 0) (t (Fin.last 0))⟧ =
            𝟙 (FundamentalGroupoid.mk (γ (t 0))) := by
        rw [hself, FundamentalGroupoid.id_eq_path_refl]
        rfl
      have hmap_id :
          d.map (FundamentalGroupoid.fromPath ⟦γ.subpath (t 0) (t (Fin.last 0))⟧) =
            𝟙 (d.obj (FundamentalGroupoid.mk (γ (t 0)))) := by
        rw [hrefl]
        exact d.map_id (FundamentalGroupoid.mk (γ (t 0)))
      exact
        (by
          exact hmap_id.heq : d.map (FundamentalGroupoid.fromPath
            ⟦γ.subpath (t 0) (t (Fin.last 0))⟧) ≍
              𝟙 (d.obj (FundamentalGroupoid.mk (γ (t 0))))).trans <|
          (by simpa [subdivision_morphism] using hid)
  | succ n ih =>
      -- Peel off the final subdivision piece. The induction hypothesis handles the unchanged
      -- prefix, while the single-segment factorization lemma identifies the terminal segment.
      simp only [subdivision_morphism]
      have hsplit := fromPath_subpath_split γ
        (t 0) (t (Fin.castSucc (Fin.last n))) (t (Fin.last (n + 1)))
      rw [← hsplit]
      have hcomp :
          d.map
              (FundamentalGroupoid.fromPath ⟦γ.subpath (t 0) (t (Fin.castSucc (Fin.last n)))⟧ ≫
                FundamentalGroupoid.fromPath
                  ⟦γ.subpath (t (Fin.castSucc (Fin.last n))) (t (Fin.last (n + 1)))⟧) =
            d.map (FundamentalGroupoid.fromPath ⟦γ.subpath (t 0) (t (Fin.castSucc (Fin.last n)))⟧) ≫
              d.map (FundamentalGroupoid.fromPath
                ⟦γ.subpath (t (Fin.castSucc (Fin.last n))) (t (Fin.last (n + 1)))⟧) := by
        exact d.map_comp _ _
      have hlast :=
        factorization_map_eq_local_subpath_morphism O hO hinter S d hd γ
          (t (Fin.castSucc (Fin.last n)))
          (t (Fin.last (n + 1)))
          (u (Fin.last n))
          (hu (Fin.last n))
      exact hcomp.heq.trans <|
        CategoryTheory.heq_comp
          (factorization_obj_eq_chosen_cover_object O hO S d hd
            (FundamentalGroupoid.mk (γ (t 0))))
          (factorization_obj_eq_chosen_cover_object O hO S d hd
            (FundamentalGroupoid.mk (γ (t (Fin.castSucc (Fin.last n))))))
          (factorization_obj_eq_chosen_cover_object O hO S d hd
            (FundamentalGroupoid.mk (γ (t (Fin.last (n + 1))))))
          (ih
            (t := fun k ↦ t k.castSucc)
            (u := fun k ↦ u k.castSucc)
            (hu := fun k ↦ hu k.castSucc))
          hlast

/-- When a subordinate subdivision starts at `0` and ends at `1`, the
corresponding factorization formula evaluates the original path class itself. -/
theorem factorization_map_eq_subdivision_morphism_zero_one
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    (d : (fundamental_groupoid_cover_cocone O).pt ⟶ S.pt)
    (hd : ∀ i, (fundamental_groupoid_cover_cocone O).ι.app i ≫ d = S.ι.app i)
    {x y : X}
    (γ : Path x y)
    {n : ℕ}
    (t : Fin (n + 1) → I)
    (u : Fin n → TopologicalSpace.IsOpenCover.Index O)
    (hu : ∀ k : Fin n, Set.range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ O (u k))
    (ht0 : t 0 = 0)
    (ht1 : t (Fin.last n) = 1) :
    d.map (FundamentalGroupoid.fromPath ⟦γ⟧) ≍
      subdivision_morphism O hO hinter S γ (t := t) (u := u) hu := by
  have hs : γ (t 0) = x := by
    -- The initial breakpoint is forced to be `0`, so the subdivision starts at the source of `γ`.
    simp [ht0]
  have ht : γ (t (Fin.last n)) = y := by
    -- Likewise the terminal breakpoint is `1`, so the subdivision ends at the target of `γ`.
    simp [ht1]
  have hsubpath :
      γ.subpath (t 0) (t (Fin.last n)) = (γ.cast hs ht) := by
    -- After rewriting the subdivision endpoints to `0` and `1`, the subpath is just `γ` with the
    -- endpoint equalities recorded explicitly in its type.
    ext s
    simp [Path.subpath, ht0, ht1]
  have hnormalize :
      d.map (FundamentalGroupoid.fromPath
        ⟦γ.subpath (t 0) (t (Fin.last n))⟧) ≍
        d.map (FundamentalGroupoid.fromPath ⟦γ⟧) := by
    have hcast :
        FundamentalGroupoid.fromPath ⟦γ.subpath (t 0) (t (Fin.last n))⟧ =
          eqToHom (congrArg FundamentalGroupoid.mk hs) ≫
            FundamentalGroupoid.fromPath ⟦γ⟧ ≫
            eqToHom (congrArg FundamentalGroupoid.mk ht).symm := by
      -- Replace the ambient subpath by the corresponding endpoint-cast of `γ`.
      rw [hsubpath]
      simpa [FundamentalGroupoid.fromPath] using
        (FundamentalGroupoid.conj_eqToHom (p := ⟦γ⟧) hs ht).symm
    -- Convert the resulting conjugation formula into the heterogeneous equality needed to compare
    -- the representative-level fixed-subdivision formula with the original path class.
    exact
      (CategoryTheory.conj_eqToHom_iff_heq
        (d.map (FundamentalGroupoid.fromPath
          ⟦γ.subpath (t 0) (t (Fin.last n))⟧))
        (d.map (FundamentalGroupoid.fromPath ⟦γ⟧))
        (congrArg d.obj (congrArg FundamentalGroupoid.mk hs))
        (congrArg d.obj (congrArg FundamentalGroupoid.mk ht))).1 <|
        by
          rw [hcast]
          change d.map (eqToHom (congrArg FundamentalGroupoid.mk hs) ≫
            (FundamentalGroupoid.fromPath ⟦γ⟧ ≫
              eqToHom (congrArg FundamentalGroupoid.mk ht).symm)) = _
          erw [d.map_comp, d.map_comp, CategoryTheory.eqToHom_map, CategoryTheory.eqToHom_map]
  exact hnormalize.symm.trans
    (factorization_map_eq_subdivision_morphism O hO hinter S d hd γ t u hu)

/-- A factorization through the canonical cover cocone is unique once
its composites with the cover legs are fixed. -/
theorem factorization_unique_of_cover_legs
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {d d' : (fundamental_groupoid_cover_cocone O).pt ⟶ S.pt}
    (hd : ∀ i, (fundamental_groupoid_cover_cocone O).ι.app i ≫ d = S.ι.app i)
    (hd' : ∀ i, (fundamental_groupoid_cover_cocone O).ι.app i ≫ d' = S.ι.app i) :
    d = d' := by
  refine Functor.hext ?_ ?_
  · intro x
    -- Both functors are forced onto the same chosen-cover object at `x`.
    exact (factorization_obj_eq_chosen_cover_object O hO S d hd x).trans
      (factorization_obj_eq_chosen_cover_object O hO S d' hd' x).symm
  · intro x y f
    refine Quotient.inductionOn f ?_
    intro γ
    obtain ⟨n, t, ht0, ht1, _hmono, u, hu⟩ := path_subdivision_data_of_open_cover O hO γ
    have hdγ :=
      factorization_map_eq_subdivision_morphism_zero_one O hO hinter S d hd γ t u hu ht0 ht1
    have hd'γ :=
      factorization_map_eq_subdivision_morphism_zero_one O hO hinter S d' hd' γ t u hu ht0 ht1
    have hdγ' :
        d.map (FundamentalGroupoid.fromPath ⟦γ⟧) ≍
          subdivision_morphism O hO hinter S γ (t := t) (u := u) hu := by
      -- The chosen subdivision begins at `0` and ends at `1`, so the ambient subpath is the
      -- original path itself.
      exact hdγ
    have hd'γ' :
        d'.map (FundamentalGroupoid.fromPath ⟦γ⟧) ≍
          subdivision_morphism O hO hinter S γ (t := t) (u := u) hu := by
      -- The same fixed subdivision computes the image under any other factorization as well.
      exact hd'γ
    exact hdγ'.trans hd'γ'.symm

/-- For a path-connected open cover closed under nonempty finite intersections, every cocone
over the fundamental-groupoid cover diagram receives a unique factorization from the canonical cocone. -/
theorem fundamental_groupoid_cover_existsUnique
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (hO : TopologicalSpace.IsOpenCover O)
    (hpath : ∀ i, PathConnectedSpace (O i))
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O)) :
    ∃! d : (fundamental_groupoid_cover_cocone O).pt ⟶ S.pt,
      ∀ i, (fundamental_groupoid_cover_cocone O).ι.app i ≫ d = S.ι.app i := by
  classical
  let _ := hpath
  have hex : ∃ d : (fundamental_groupoid_cover_cocone O).pt ⟶ S.pt,
      ∀ i, (fundamental_groupoid_cover_cocone O).ι.app i ≫ d = S.ι.app i := by
    -- Build the candidate factorization by sending each point of `Π(X)` to the chosen-cover
    -- object and each path class to the subdivision composite of a chosen subordinate
    -- representative subdivision.
    refine ⟨
      { obj := fun x ↦ chosen_cover_object O hO S x.as
        map := ?_
        map_id := ?_
        map_comp := ?_ },
      ?_⟩
    · intro x y p
      -- Package the representative-level subdivision composite into a named construction before
      -- descending it to the path-homotopy quotient.
      refine Quotient.lift (fun γ : Path x.as y.as ↦ chosen_subdivision_morphism O hO hinter S γ) ?_ p
      · intro γ γ' hγ
        -- Delegate the quotient well-definedness proof to the source-faithful homotopy-invariance
        -- lemma for the chosen subdivision construction.
        exact chosen_subdivision_morphism_eq_of_homotopic hO hinter S hγ
    · intro x
      -- The chosen subdivision of a constant path computes the identity morphism.
      change chosen_subdivision_morphism O hO hinter S (Path.refl x.as) = _
      exact chosen_subdivision_morphism_refl hO hinter S x.as
    · intro x y z p q
      refine Quotient.inductionOn₂ p q ?_
      intro γ δ
      -- On representatives, the chosen subdivision of a concatenation is computed by composing
      -- the chosen subdivisions of the two factors.
      change
        chosen_subdivision_morphism O hO hinter S (γ.trans δ) =
          chosen_subdivision_morphism O hO hinter S γ ≫
            chosen_subdivision_morphism O hO hinter S δ
      exact chosen_subdivision_morphism_trans hO hinter S γ δ
    · intro i
      -- Compare the factorization and the `i`-th cocone leg objectwise by the chosen-cover
      -- overlap equality, and compare them on path classes using the one-open subdivision model.
      refine Functor.hext ?_ ?_
      · intro x
        change chosen_cover_object O hO S x.as.1 = (S.ι.app i).obj x
        exact chosen_cover_object_eq_of_mem hO hinter S (i := i) (x := x.as.1)
            (show x.as.1 ∈ O i by exact x.as.2)
      · intro x y p
        refine Quotient.inductionOn p ?_
        intro γ
        have hxeq : chosen_cover_object O hO S x.as.1 = (S.ι.app i).obj x := by
          exact
            chosen_cover_object_eq_of_mem hO hinter S (i := i) (x := x.as.1)
              (show x.as.1 ∈ O i by exact x.as.2)
        have hyeq : chosen_cover_object O hO S y.as.1 = (S.ι.app i).obj y := by
          exact
            chosen_cover_object_eq_of_mem hO hinter S (i := i) (x := y.as.1)
              (show y.as.1 ∈ O i by exact y.as.2)
        change chosen_subdivision_morphism O hO hinter S
            (γ.map (show Continuous ((↑) : O i → X) by continuity)) ≍
          (S.ι.app i).map (FundamentalGroupoid.fromPath ⟦γ⟧)
        exact
          (CategoryTheory.conj_eqToHom_iff_heq
            (chosen_subdivision_morphism O hO hinter S
              (γ.map (show Continuous ((↑) : O i → X) by continuity)))
            ((S.ι.app i).map (FundamentalGroupoid.fromPath ⟦γ⟧))
            hxeq
            hyeq).1 <|
            chosen_subdivision_morphism_eq_cover_leg_map
              (hO := hO)
              (hinter := hinter)
              (S := S)
              (i := i)
              (x := x.as)
              (y := y.as)
              (γ := γ)
  rcases hex with ⟨d, hd⟩
  refine ⟨d, hd, ?_⟩
  intro d' hd'
  -- Any two such factorizations agree on objects and on every representative path, hence are
  -- equal as functors out of the fundamental groupoid.
  exact (factorization_unique_of_cover_legs O hO hinter S (d := d) (d' := d') hd hd').symm

/-- If `O` is an open cover of `X` by path-connected open subsets and `O` is
closed under nonempty finite intersections, then the canonical cocone from the diagram `U ↦ Π(U)` to
`Π(X)` is a colimit cocone. -/
def fundamental_groupoid_is_colimit_of_path_connected_open_cover
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (hO : TopologicalSpace.IsOpenCover O)
    (hpath : ∀ i, PathConnectedSpace (O i))
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O) :
    IsColimit (fundamental_groupoid_cover_cocone O) :=
  -- Reduce the colimit claim to the unique factorization property isolated above.
  IsColimit.ofExistsUnique (fundamental_groupoid_cover_existsUnique O hO hpath hinter)
