/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Xinyi Guo, Siyuan Shao, Zaiwen Wen
-/

module

public import ReasLib.Geometry.Convex.Cone.Closed
import ReasLib.Analysis.Convex.MixedHull.Directions

public import ReasLib.Analysis.Convex.MixedHull
public import Mathlib.Topology.Bornology.Basic
public import Mathlib.Analysis.Normed.Group.Constructions

@[expose] public section

open scoped BigOperators Pointwise
open Topology

/-- A convex set `C ⊆ ℝ^n` is called finitely generated if it is the mixed convex
hull of finitely many points and directions . Equivalently, there exist
vectors `a₁, …, a_m` and an integer `k` with `0 ≤ k ≤ m` such that `C` consists exactly of all
vectors of the form `x = λ₁ a₁ + ··· + λ_m a_m` with `λ₁ + ··· + λ_k = 1` and `λ_i ≥ 0` for
`i = 1, …, m`. -/
def IsFinitelyGeneratedConvexSet (n : ℕ) (C : Set (Fin n → ℝ)) : Prop :=
  ∃ (S₀ S₁ : Set (Fin n → ℝ)),
    Set.Finite S₀ ∧ Set.Finite S₁ ∧ C = mixedConvexHull (n := n) S₀ S₁

/-- The linear image of a finitely generated convex set is finitely generated. -/
theorem IsFinitelyGeneratedConvexSet.linear_image {n m : ℕ} {C : Set (Fin n → ℝ)}
    (hC : IsFinitelyGeneratedConvexSet n C) (L : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) :
    IsFinitelyGeneratedConvexSet m (L '' C) := by
  obtain ⟨S₀, S₁, h₀, h₁, rfl⟩ := hC
  exact ⟨L '' S₀, L '' S₁, h₀.image L, h₁.image L, L.image_mixedConvexHull S₀ S₁⟩

/-- A finitely generated convex set is the mixed convex hull of a finite indexed family
of points and a finite indexed family of directions. -/
theorem IsFinitelyGeneratedConvexSet.exists_range_mixedConvexHull {n : ℕ}
    {C : Set (Fin n → ℝ)} (hC : IsFinitelyGeneratedConvexSet n C) :
    ∃ (k m : ℕ) (p : Fin k → Fin n → ℝ) (d : Fin m → Fin n → ℝ),
      C = mixedConvexHull (Set.range p) (Set.range d) := by
  obtain ⟨S₀, S₁, h₀, h₁, hHull⟩ := hC
  obtain ⟨k, ⟨e₀⟩⟩ := @Finite.exists_equiv_fin S₀ h₀.to_subtype
  obtain ⟨m, ⟨e₁⟩⟩ := @Finite.exists_equiv_fin S₁ h₁.to_subtype
  let p : Fin k → Fin n → ℝ := fun i => (e₀.symm i).val
  let d : Fin m → Fin n → ℝ := fun i => (e₁.symm i).val
  have hp : Set.range p = S₀ := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact (e₀.symm i).property
    · intro hx
      exact ⟨e₀ ⟨x, hx⟩, by simp [p]⟩
  have hd : Set.range d = S₁ := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact (e₁.symm i).property
    · intro hx
      exact ⟨e₁ ⟨x, hx⟩, by simp [d]⟩
  exact ⟨k, m, p, d, by rw [hp, hd, hHull]⟩

/-- Let `C ⊆ ℝ^n` be a finitely generated convex cone. A finite set
`{a₁, …, a_m}` is called a set of generators of `C` if
`C = {∑ i, λ i • a i | λ i ≥ 0}` (equivalently, `C = convexConeGenerated n (Set.range a)`). -/
def IsGeneratingSetForConvexCone (n m : ℕ) (C : Set (Fin n → ℝ))
    (a : Fin m → Fin n → ℝ) : Prop :=
  C =
    {x : Fin n → ℝ |
      ∃ lam : Fin m → ℝ, (∀ i, 0 ≤ lam i) ∧ x = ∑ i, lam i • a i}

/-- The unbounded finitely generated convex sets may be regarded as generalized
polytopes having certain vertices at infinity. -/
def IsGeneralizedPolytopeWithVerticesAtInfinity (n : ℕ) (C : Set (Fin n → ℝ)) : Prop :=
  IsFinitelyGeneratedConvexSet n C ∧ ¬ Bornology.IsBounded C

/-- The closure of the convex-cone hull of a mixed convex hull is the cone generated
by the union of its point and direction sets when both are finite and the point set
is nonempty. -/
lemma closure_convexConeHull_mixedConvexHull_eq_cone
    {d : ℕ} {S₀ S₁ : Set (Fin d → ℝ)}
    (hS₀fin : Set.Finite S₀)
    (hS₁fin : Set.Finite S₁)
    (hS₀ne : S₀.Nonempty) :
    closure ((ConvexCone.hull ℝ (mixedConvexHull (n := d) S₀ S₁) : Set (Fin d → ℝ))) =
      cone d (S₀ ∪ S₁) := by
  let M : Set (Fin d → ℝ) := mixedConvexHull (n := d) S₀ S₁
  have hM_nonempty : M.Nonempty := by
    rcases hS₀ne with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    exact points_subset_mixedConvexHull
      (d := d) (S₀ := S₀) (S₁ := S₁) hx
  let P := PointedCone.hull ℝ (S₀ ∪ S₁)
  have hcone : cone d (S₀ ∪ S₁) = (P : Set (Fin d → ℝ)) :=
    cone_eq_pointedConeHull d _
  have hcone_convex : Convex ℝ (cone d (S₀ ∪ S₁)) := hcone ▸ P.convex
  have hS₀_subset_cone : S₀ ⊆ cone d (S₀ ∪ S₁) := by
    rw [hcone]
    exact fun _ hx => PointedCone.subset_hull (Or.inl hx)
  have hrecedes :
      ∀ ⦃dir⦄, dir ∈ S₁ → ∀ ⦃x⦄, x ∈ cone d (S₀ ∪ S₁) →
        ∀ t : ℝ, 0 ≤ t → x + t • dir ∈ cone d (S₀ ∪ S₁) := by
    rw [hcone]
    intro dir hdir x hx t ht
    exact P.add_mem hx (P.smul_mem ht (PointedCone.subset_hull (Or.inr hdir)))
  have hM_subset_cone : M ⊆ cone d (S₀ ∪ S₁) := by
    refine mixedConvexHull_subset_of_convex_of_subset_of_recedes
      (n := d) (S₀ := S₀) (S₁ := S₁)
      (Ccand := cone d (S₀ ∪ S₁)) hcone_convex hS₀_subset_cone hrecedes
  have hcone_closed : IsClosed (cone d (S₀ ∪ S₁)) :=
    isClosed_coordinateCone_of_finite
      (m := d) (T := S₀ ∪ S₁) (hS₀fin.union hS₁fin)
  have hHullM_subset_cone :
      (ConvexCone.hull ℝ M : Set (Fin d → ℝ)) ⊆ cone d (S₀ ∪ S₁) := by
    rw [hcone] at hM_subset_cone ⊢
    exact ConvexCone.hull_min (C := P.toConvexCone) hM_subset_cone
  have hsubset_left :
      closure ((ConvexCone.hull ℝ M : Set (Fin d → ℝ))) ⊆ cone d (S₀ ∪ S₁) := by
    exact closure_minimal hHullM_subset_cone hcone_closed
  have hS₀_subset_closureHull :
      S₀ ⊆ closure ((ConvexCone.hull ℝ M : Set (Fin d → ℝ))) := by
    intro x hx
    have hxM : x ∈ M :=
      points_subset_mixedConvexHull
        (d := d) (S₀ := S₀) (S₁ := S₁) hx
    exact subset_closure (ConvexCone.subset_hull hxM)
  have hS₁_subset_closureHull :
      S₁ ⊆ closure ((ConvexCone.hull ℝ M : Set (Fin d → ℝ))) := by
    intro dir hdir
    have hdir_rec : dir ∈ Set.rayRecessionCone ℝ M :=
      rayRecessionCone_mixedConvexHull_contains
        (n := d) (S₀ := S₀) (S₁ := S₁) hdir
    exact Set.rayRecessionCone_subset_closure_convexConeHull hM_nonempty hdir_rec
  have hUnion_subset_closureHull :
      S₀ ∪ S₁ ⊆ closure ((ConvexCone.hull ℝ M : Set (Fin d → ℝ))) := by
    intro x hx
    rcases hx with hx0 | hx1
    · exact hS₀_subset_closureHull hx0
    · exact hS₁_subset_closureHull hx1
  let Ccl : ConvexCone ℝ (Fin d → ℝ) := (ConvexCone.hull ℝ M).closure
  have hHullUnion_subset_closure :
      (ConvexCone.hull ℝ (S₀ ∪ S₁) : Set (Fin d → ℝ)) ⊆
        closure ((ConvexCone.hull ℝ M : Set (Fin d → ℝ))) := by
    have hHullUnion_subset_Ccl :
        (ConvexCone.hull ℝ (S₀ ∪ S₁) : Set (Fin d → ℝ)) ⊆ (Ccl : Set (Fin d → ℝ)) :=
      ConvexCone.hull_min (s := S₀ ∪ S₁) (C := Ccl) hUnion_subset_closureHull
    simpa [Ccl] using hHullUnion_subset_Ccl
  have hzero_mem_closureHullM :
      (0 : Fin d → ℝ) ∈ closure (ConvexCone.hull ℝ M : Set (Fin d → ℝ)) :=
    Set.rayRecessionCone_subset_closure_convexConeHull hM_nonempty
      Set.zero_mem_rayRecessionCone
  refine Set.Subset.antisymm hsubset_left ?_
  rw [hcone, ← insert_zero_convexCone_hull_eq_pointedCone_hull]
  exact Set.insert_subset_iff.mpr ⟨hzero_mem_closureHullM, hHullUnion_subset_closure⟩

/-- The direction generators of a mixed convex hull containing the origin belong to its carrier. -/
private theorem directions_subset_of_eq_mixedConvexHull_of_zero_mem
    {n : ℕ} {C S₀ S₁ : Set (Fin n → ℝ)}
    (hCeq : C = mixedConvexHull (n := n) S₀ S₁) (hC0 : (0 : Fin n → ℝ) ∈ C) :
    S₁ ⊆ C := by
  rw [hCeq] at hC0 ⊢
  intro dir hdir
  exact Set.rayRecessionCone_subset_of_zero_mem hC0
    (rayRecessionCone_mixedConvexHull_contains (n := n) (S₀ := S₀) hdir)

/-- If a mixed convex hull with finitely many point and direction generators contains
the origin, its origin-adjoined convex-cone hull is the cone generated by their union. -/
theorem coneHull_mixedConvexHull_eq_cone_of_zero_mem
    {n : ℕ} {C S₀ S₁ : Set (Fin n → ℝ)}
    (hCeq : C = mixedConvexHull (n := n) S₀ S₁)
    (hS₀fin : S₀.Finite) (hS₁fin : S₁.Finite) (hC0 : (0 : Fin n → ℝ) ∈ C) :
    insert 0 (ConvexCone.hull ℝ C : Set (Fin n → ℝ)) = cone n (S₀ ∪ S₁) := by
  have hCne : C.Nonempty := ⟨0, hC0⟩
  have hMixed_nonempty : (mixedConvexHull (n := n) S₀ S₁).Nonempty := hCeq ▸ hCne
  have hS₀ne : S₀.Nonempty :=
    points_nonempty_of_mixedConvexHull_nonempty (n := n) (S₀ := S₀) (S₁ := S₁) hMixed_nonempty
  have hclosure :
      closure (insert 0 (ConvexCone.hull ℝ C : Set (Fin n → ℝ))) = cone n (S₀ ∪ S₁) := by
    rw [ConvexCone.closure_insert_zero_hull hCne, hCeq]
    exact closure_convexConeHull_mixedConvexHull_eq_cone hS₀fin hS₁fin hS₀ne
  have hS₀_subset_C : S₀ ⊆ C := by
    rw [hCeq]
    exact points_subset_mixedConvexHull (d := n) (S₀ := S₀) (S₁ := S₁)
  have hS₁_subset_C : S₁ ⊆ C :=
    directions_subset_of_eq_mixedConvexHull_of_zero_mem hCeq hC0
  have hHull_subset :
      (ConvexCone.hull ℝ (S₀ ∪ S₁) : Set (Fin n → ℝ)) ⊆
        (ConvexCone.hull ℝ C : Set (Fin n → ℝ)) :=
    ConvexCone.hull_min (C := ConvexCone.hull ℝ C)
      ((Set.union_subset hS₀_subset_C hS₁_subset_C).trans ConvexCone.subset_hull)
  apply Set.Subset.antisymm
  · rw [← hclosure]
    exact subset_closure
  · rw [cone_eq_pointedConeHull, ← insert_zero_convexCone_hull_eq_pointedCone_hull]
    exact Set.insert_subset_iff.mpr
      ⟨Set.mem_insert _ _, hHull_subset.trans (Set.subset_insert _ _)⟩
