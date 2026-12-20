/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Extreme
public import ReasLib.Data.Finset.Laminar
public import ReasLib.Optimization.SubmodularPolyhedron
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import ReasLib.Analysis.Convex.MatrixPolyhedron.ActiveRows
import ReasLib.LinearAlgebra.Matrix.Incidence

/-!
# Tight inequalities at vertices of submodular polyhedra

At an extreme point of a submodular polyhedron on a finite ground set, the
tight subset inequalities include a family whose indicator vectors form a
basis. The module proves that this family can be chosen laminar, so any two
of its subsets are nested or disjoint. The construction uses an exposing
linear objective and the chain of prefixes in the associated greedy order.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014), Section 4.12.
-/

open scoped BigOperators Matrix

public section

namespace SubmodularPolyhedron

/-- A row of the integer support matrix cast to `ℝ` is the real indicator of its support. -/
private theorem supportRow_eq_indicator
    {V : Type} [DecidableEq V]
    (𝒮 : Finset (Finset V)) (S : 𝒮) :
    ((Matrix.ofRowSupports 𝒮 : Matrix 𝒮 V ℤ).map (Int.castRingHom ℝ) S) =
      (fun v ↦ if v ∈ (S : Finset V) then (1 : ℝ) else 0) := by
  funext v
  by_cases h : v ∈ (S : Finset V) <;> simp [Matrix.ofRowSupports_apply, h]

/-- Incidence vectors satisfy the standard uncrossing identity. -/
private lemma incidenceVector_inter_union_add {V : Type*} [DecidableEq V] (S T : Finset V) :
    (fun j ↦ if j ∈ S then (1 : ℝ) else 0) + (fun j ↦ if j ∈ T then 1 else 0) =
      (fun j ↦ if j ∈ S ∩ T then (1 : ℝ) else 0) + (fun j ↦ if j ∈ S ∪ T then 1 else 0) := by
  -- Check the four membership cases for each coordinate.
  ext j
  by_cases hS : j ∈ S
  · by_cases hT : j ∈ T
    · simp [hS, hT]
    · simp [hS, hT]
  · by_cases hT : j ∈ T
    · simp [hS, hT]
    · simp [hS, hT]

/-- On `Fin n`, an extreme point admits `n` tight subset inequalities with linearly independent
incidence vectors. -/
private lemma exists_independent_tight_family_fin {n : ℕ} (f : Finset (Fin n) → ℝ)
    {xbar : Fin n → ℝ} (hxbar_vertex : xbar ∈ (submodularPolyhedron f).extremePoints ℝ) :
    ∃ T : Fin n → Finset (Fin n),
      (∀ i : Fin n, (T i).sum xbar = f (T i)) ∧
        LinearIndependent ℝ (fun i : Fin n ↦ fun j ↦ if j ∈ T i then (1 : ℝ) else 0) := by
  classical
  let m : ℕ := Fintype.card (Finset (Fin n))
  let e : Fin m ≃ Finset (Fin n) := (Fintype.equivFin (Finset (Fin n))).symm
  let 𝒮 : Finset (Finset (Fin n)) := Finset.univ.image e
  have he_mem : ∀ i : Fin m, e i ∈ 𝒮 := by
    intro i
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  let A : Matrix (Fin m) (Fin n) ℝ := fun i ↦
    ((Matrix.ofRowSupports 𝒮 : Matrix 𝒮 (Fin n) ℤ).map (Int.castRingHom ℝ) ⟨e i, he_mem i⟩)
  let b : Fin m → ℝ := fun i ↦ f (e i)
  have hA_mulVec (x : Fin n → ℝ) (i : Fin m) : (A *ᵥ x) i = (e i).sum x := by
    simpa only [A, Matrix.mulVec_apply_eq_sum] using!
      Matrix.ofRowSupports_mulVec_apply 𝒮 x ⟨e i, he_mem i⟩
  have hpoly :
      submodularPolyhedron f = primal_feasible_region A b := by
    ext x
    constructor
    · intro hx
      rw [mem_submodularPolyhedron_iff] at hx
      rw [mem_primal_feasible_region_iff]
      intro i
      simpa [b, hA_mulVec x i] using hx (e i)
    · intro hx
      rw [mem_primal_feasible_region_iff] at hx
      intro S
      obtain ⟨i, rfl⟩ := e.surjective S
      simpa [b, hA_mulVec x i] using hx i
  have hxbar_polyhedron : xbar ∈ primal_feasible_region A b := by
    -- An extreme point belongs to the polyhedron itself.
    simpa [hpoly] using extremePoints_subset hxbar_vertex
  have hxbar_vertex_matrix : xbar ∈ (primal_feasible_region A b).extremePoints ℝ := by
    -- Rewrite the extreme-point hypothesis through the matrix presentation.
    simpa [hpoly] using hxbar_vertex
  obtain ⟨I, hactive, hlinear⟩ :=
    Matrix.exists_independent_active_rows_of_extremePoint A b hxbar_polyhedron
      hxbar_vertex_matrix
  refine ⟨fun i ↦ e (I i), ?_⟩
  constructor
  · intro i
    simpa [b, hA_mulVec xbar (I i)] using hactive i
  · have hrows :
        (fun i : Fin n ↦ A (I i)) =
          (fun i : Fin n ↦ fun j ↦ if j ∈ e (I i) then (1 : ℝ) else 0) := by
      funext i
      simpa [A] using supportRow_eq_indicator 𝒮 ⟨e (I i), he_mem (I i)⟩
    simpa [hrows] using hlinear

/-- A vertex yields `|α|` active subset inequalities with linearly
independent incidence vectors. -/
lemma exists_independent_tight_family {α : Type} [Fintype α] [DecidableEq α]
    (f : Finset α → ℝ) {xbar : α → ℝ}
    (hxbar_vertex : xbar ∈ (submodularPolyhedron f).extremePoints ℝ) :
    ∃ T : α → Finset α,
      (∀ i : α, (T i).sum xbar = f (T i)) ∧
        LinearIndependent ℝ (fun i : α ↦ fun j ↦ if j ∈ T i then (1 : ℝ) else 0) := by
  classical
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  let L : (α → ℝ) ≃ₗ[ℝ] Fin (Fintype.card α) → ℝ := LinearEquiv.funCongrLeft ℝ ℝ e
  let fFin : Finset (Fin (Fintype.card α)) → ℝ := f ∘ e.finsetCongr
  have hmem_congr (x : α → ℝ) : L x ∈ submodularPolyhedron fFin ↔ x ∈ submodularPolyhedron f := by
    rw [mem_submodularPolyhedron_iff, mem_submodularPolyhedron_iff]
    constructor
    · intro hx T
      calc
        T.sum x = (e.finsetCongr (e.finsetCongr.symm T)).sum x :=
          congrArg (fun U : Finset α ↦ U.sum x) (e.finsetCongr.apply_symm_apply T).symm
        _ = (e.finsetCongr.symm T).sum (L x) :=
          Finset.sum_map (e.finsetCongr.symm T) e.toEmbedding x
        _ ≤ fFin (e.finsetCongr.symm T) := hx (e.finsetCongr.symm T)
        _ = f T := congrArg f (e.finsetCongr.apply_symm_apply T)
    · intro hx S
      simpa [fFin, L, LinearEquiv.funCongrLeft_apply, Finset.sum_map] using hx (e.finsetCongr S)
  have himage :
      L '' submodularPolyhedron f = submodularPolyhedron fFin := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hmem_congr x).2 hx
    · intro hy
      refine ⟨L.symm y, ?_, ?_⟩
      · exact (hmem_congr (L.symm y)).1 (by
          convert hy using 1
          ext i
          simp [L])
      · ext i
        simp [L]
  have hxbar_vertex_fin : L xbar ∈ (submodularPolyhedron fFin).extremePoints ℝ := by
    have himage_extreme :
        L '' (submodularPolyhedron f).extremePoints ℝ =
          (submodularPolyhedron fFin).extremePoints ℝ := by
      rw [image_extremePoints, himage]
    rw [← himage_extreme]
    exact ⟨xbar, hxbar_vertex, rfl⟩
  obtain ⟨TFin, hactiveFin, hlinearFin⟩ :=
    exists_independent_tight_family_fin fFin hxbar_vertex_fin
  let T : α → Finset α := fun i ↦ e.finsetCongr (TFin (Fintype.equivFin α i))
  refine ⟨T, ?_⟩
  constructor
  · intro i
    calc
      (T i).sum xbar = (TFin (Fintype.equivFin α i)).sum (L xbar) :=
        Finset.sum_map (TFin (Fintype.equivFin α i)) e.toEmbedding xbar
      _ = f (T i) := hactiveFin (Fintype.equivFin α i)
  · have hlinearMapped :
        LinearIndependent ℝ
          (L.symm.toLinearMap ∘
            (fun i : Fin (Fintype.card α) ↦ fun j ↦ if j ∈ TFin i then (1 : ℝ) else 0)) := by
      simpa using hlinearFin.map' L.symm.toLinearMap (by simp)
    have hlinearReindexed :
        LinearIndependent ℝ
          (fun i : α ↦
            L.symm (fun j ↦ if j ∈ TFin (Fintype.equivFin α i) then (1 : ℝ) else 0)) := by
      exact (linearIndependent_equiv (Fintype.equivFin α)).2 hlinearMapped
    have hT :
        (fun i : α ↦ L.symm (fun j ↦ if j ∈ TFin (Fintype.equivFin α i) then (1 : ℝ) else 0)) =
          (fun i : α ↦ fun j ↦ if j ∈ T i then (1 : ℝ) else 0) := by
      funext i j
      simp [T, L, LinearEquiv.funCongrLeft_apply, Equiv.finsetCongr_apply, Finset.mem_map_equiv]
    simpa [hT] using hlinearReindexed

/-- The supporting objective obtained by summing the active incidence
rows. -/
private def activeFamilyObjective {α : Type*} [Fintype α] [DecidableEq α]
    (T : α → Finset α) : α → ℝ :=
  fun j ↦ ∑ i, if j ∈ T i then (1 : ℝ) else 0

/-- The row-sum objective is the sum of the active subset sums. -/
private lemma dot_activeFamilyObjective_eq_sum
    {α : Type*} [Fintype α] [DecidableEq α]
    (T : α → Finset α) (x : α → ℝ) :
    activeFamilyObjective T ⬝ᵥ x = ∑ i, (T i).sum x := by
  calc
    activeFamilyObjective T ⬝ᵥ x
        = ∑ j, (∑ i, if j ∈ T i then (1 : ℝ) else 0) * x j := by
            simp [activeFamilyObjective, dotProduct]
    _ = ∑ j, ∑ i, (if j ∈ T i then (1 : ℝ) else 0) * x j := by
          refine Finset.sum_congr rfl ?_
          intro j hj
          rw [Finset.sum_mul]
    _ = ∑ i, ∑ j, (if j ∈ T i then (1 : ℝ) else 0) * x j := by
          rw [Finset.sum_comm]
    _ = ∑ i, (T i).sum x := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          simp

/-- A vector orthogonal to every member of a family is orthogonal to its linear span. -/
private lemma dot_eq_zero_of_mem_span
    {α : Type} [Fintype α] [DecidableEq α]
    {v : α → α → ℝ} {d w : α → ℝ}
    (hdot : ∀ i : α, v i ⬝ᵥ d = 0)
    (hw : w ∈ Submodule.span ℝ (Set.range v)) :
    w ⬝ᵥ d = 0 := by
  let Z : Submodule ℝ (α → ℝ) :=
    { carrier := {z | z ⬝ᵥ d = 0}
      zero_mem' := by
        simp [dotProduct]
      add_mem' := by
        intro x y hx hy
        have hx0 : x ⬝ᵥ d = 0 := by simpa using hx
        have hy0 : y ⬝ᵥ d = 0 := by simpa using hy
        change (x + y) ⬝ᵥ d = 0
        rw [add_dotProduct, hx0, hy0]
        simp
      smul_mem' := by
        intro a z hz
        have hz0 : z ⬝ᵥ d = 0 := by simpa using hz
        change (a • z) ⬝ᵥ d = 0
        rw [smul_dotProduct, hz0]
        simp }
  have hrange : Set.range v ⊆ (Z : Set (α → ℝ)) := by
    intro z hz
    rcases hz with ⟨i, rfl⟩
    exact hdot i
  have hspan_le : Submodule.span ℝ (Set.range v) ≤ Z := Submodule.span_le.mpr hrange
  exact hspan_le hw

/-- Two points with equal subset sums on a full family of independent incidence vectors coincide. -/
private lemma eq_of_eq_activeSums_of_linearIndependent
    {α : Type} [Fintype α] [DecidableEq α]
    {T : α → Finset α}
    (hlinear :
      LinearIndependent ℝ (fun i : α ↦ fun j ↦ if j ∈ T i then (1 : ℝ) else 0))
    {x y : α → ℝ}
    (hxy : ∀ i : α, (T i).sum x = (T i).sum y) :
    x = y := by
  classical
  let v : α → α → ℝ := fun i j ↦ if j ∈ T i then (1 : ℝ) else 0
  have hv : LinearIndependent ℝ v := by
    simpa [v] using hlinear
  have hspan : Submodule.span ℝ (Set.range v) = ⊤ := by
    refine hv.span_eq_top_of_card_eq_finrank' ?_
    simp [Module.finrank_fintype_fun_eq_card]
  have hdot_zero : ∀ i : α, v i ⬝ᵥ (x - y) = 0 := by
    intro i
    calc
      v i ⬝ᵥ (x - y)
          = Finset.sum (T i) (fun j ↦ x j - y j) := by
              simp [v, dotProduct]
      _ = (T i).sum x - (T i).sum y := by
            rw [Finset.sum_sub_distrib]
      _ = 0 := sub_eq_zero.mpr (hxy i)
  ext j
  have hsingle : (Pi.single j (1 : ℝ) : α → ℝ) ∈ Submodule.span ℝ (Set.range v) := by
    rw [hspan]
    simp
  have hj_zero : (Pi.single j (1 : ℝ) : α → ℝ) ⬝ᵥ (x - y) = 0 :=
    dot_eq_zero_of_mem_span hdot_zero hsingle
  have hj_eq : x j - y j = 0 := by
    simpa using (single_one_dotProduct j (x - y)).symm.trans hj_zero
  exact sub_eq_zero.mp hj_eq

/-- The row-sum objective exposes `xbar` uniquely among feasible points
once the active rows are linearly independent. -/
private lemma activeFamilyObjective_uniquely_maximizes
    {α : Type} [Fintype α] [DecidableEq α]
    (f : Finset α → ℝ) {xbar : α → ℝ}
    (hxbar_mem : xbar ∈ submodularPolyhedron f) {T : α → Finset α}
    (hactive : ∀ i : α, (T i).sum xbar = f (T i))
    (hlinear :
      LinearIndependent ℝ (fun i : α ↦ fun j ↦ if j ∈ T i then (1 : ℝ) else 0)) :
    (∀ x : α → ℝ,
        x ∈ submodularPolyhedron f →
          activeFamilyObjective T ⬝ᵥ x ≤ activeFamilyObjective T ⬝ᵥ xbar) ∧
      (∀ x : α → ℝ,
        x ∈ submodularPolyhedron f →
          activeFamilyObjective T ⬝ᵥ x = activeFamilyObjective T ⬝ᵥ xbar →
            x = xbar) := by
  constructor
  · intro x hx
    -- Sum the defining subset inequalities over the active family.
    calc
      activeFamilyObjective T ⬝ᵥ x = ∑ i, (T i).sum x := by
        simpa using dot_activeFamilyObjective_eq_sum T x
      _ ≤ ∑ i, f (T i) := by
        exact Finset.sum_le_sum fun i hi ↦ hx (T i)
      _ = ∑ i, (T i).sum xbar := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        exact (hactive i).symm
      _ = activeFamilyObjective T ⬝ᵥ xbar := by
        simpa using (dot_activeFamilyObjective_eq_sum T xbar).symm
  · intro x hx hx_eq
    have hsum_eq :
        ∑ i, f (T i) = ∑ i, (T i).sum x := by
      calc
        ∑ i, f (T i) = activeFamilyObjective T ⬝ᵥ xbar := by
          rw [dot_activeFamilyObjective_eq_sum T xbar]
          refine Finset.sum_congr rfl ?_
          intro i hi
          exact (hactive i).symm
        _ = activeFamilyObjective T ⬝ᵥ x := hx_eq.symm
        _ = ∑ i, (T i).sum x := dot_activeFamilyObjective_eq_sum T x
    have hrow_eq : ∀ i : α, (T i).sum x = f (T i) := by
      intro i
      have hle_row : (T i).sum x ≤ f (T i) := hx (T i)
      have hsum_zero : ∑ j, (f (T j) - (T j).sum x) = 0 := by
        calc
          ∑ j, (f (T j) - (T j).sum x) = ∑ j, f (T j) - ∑ j, (T j).sum x := by
            rw [Finset.sum_sub_distrib]
          _ = 0 := by
            linarith [hsum_eq]
      have hzero_all : ∀ j, f (T j) - (T j).sum x = 0 := by
        have hnonneg : ∀ j ∈ Finset.univ, 0 ≤ f (T j) - (T j).sum x := by
          intro j hj
          exact sub_nonneg.mpr (hx (T j))
        simpa using (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero
      have hcurrent_ge : f (T i) ≤ (T i).sum x := by
        linarith [hzero_all i]
      exact le_antisymm hle_row hcurrent_ge
    have hxbar_rows : ∀ i : α, (T i).sum x = (T i).sum xbar := by
      intro i
      rw [hrow_eq i, hactive i]
    exact eq_of_eq_activeSums_of_linearIndependent hlinear hxbar_rows

/-- A feasible point with a full family of tight, independent subset inequalities uniquely
maximizes a linear objective, namely the sum of their incidence vectors. -/
private lemma exists_exposingObjective_of_activeFamily
    {α : Type} [Fintype α] [DecidableEq α]
    (f : Finset α → ℝ) {xbar : α → ℝ}
    (hxbar_mem : xbar ∈ submodularPolyhedron f) {T : α → Finset α}
    (hactive : ∀ i : α, (T i).sum xbar = f (T i))
    (hlinear :
      LinearIndependent ℝ (fun i : α ↦ fun j ↦ if j ∈ T i then (1 : ℝ) else 0)) :
    ∃ c : α → ℝ,
      (∀ x : α → ℝ, x ∈ submodularPolyhedron f → c ⬝ᵥ x ≤ c ⬝ᵥ xbar) ∧
        (∀ x : α → ℝ, x ∈ submodularPolyhedron f → c ⬝ᵥ x = c ⬝ᵥ xbar → x = xbar) := by
  refine ⟨activeFamilyObjective T, ?_⟩
  exact activeFamilyObjective_uniquely_maximizes f hxbar_mem hactive hlinear

/-- Normalize a set function by setting its empty-set value to zero. -/
private def normalizeEmpty {α : Type*} [DecidableEq α] (f : Finset α → ℝ) : Finset α → ℝ :=
  fun S ↦ if S = ∅ then 0 else f S

/-- The normalization sets the empty-set value to `0`. -/
@[simp] private lemma normalizeEmpty_empty {α : Type*} [DecidableEq α] (f : Finset α → ℝ) :
    normalizeEmpty f ∅ = 0 := by
  simp [normalizeEmpty]

/-- The normalization agrees with the original function on nonempty
subsets. -/
private lemma normalizeEmpty_of_ne_empty {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) {S : Finset α}
    (hS : S ≠ ∅) :
    normalizeEmpty f S = f S := by
  simp [normalizeEmpty, hS]

/-- If `f ∅` is nonnegative, replacing the empty-set value by zero preserves
submodularity. -/
private lemma submodular_normalizeEmpty {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (hf : Submodular f) (hEmptyNonneg : 0 ≤ f ∅) :
    Submodular (normalizeEmpty f) := by
  intro S T
  by_cases hS : S = ∅
  · subst hS
    simp [normalizeEmpty, hEmptyNonneg]
  by_cases hT : T = ∅
  · subst hT
    simp [normalizeEmpty, hEmptyNonneg]
  by_cases hI : S ∩ T = ∅
  · have hsub : f (S ∩ T) + f (S ∪ T) ≤ f S + f T := hf S T
    have hzero : 0 ≤ f (S ∩ T) := by
      simpa [hI] using hEmptyNonneg
    have hmain : f (S ∪ T) ≤ f S + f T := by
      linarith
    simpa [normalizeEmpty, hS, hT, hI] using hmain
  · simpa [normalizeEmpty, hS, hT, hI] using hf S T

/-- When `f ∅` is nonnegative, replacing it by zero preserves the submodular polyhedron. -/
private lemma mem_normalizeEmpty_iff {α : Type*}
    [DecidableEq α]
    (f : Finset α → ℝ) (hEmptyNonneg : 0 ≤ f ∅) {x : α → ℝ} :
    x ∈ submodularPolyhedron (normalizeEmpty f) ↔ x ∈ submodularPolyhedron f := by
  rw [mem_submodularPolyhedron_iff, mem_submodularPolyhedron_iff]
  constructor
  · intro hx S
    by_cases hS : S = ∅
    · subst hS
      simpa using hEmptyNonneg
    · simpa [normalizeEmpty, hS] using hx S
  · intro hx S
    by_cases hS : S = ∅
    · subst hS
      simp [normalizeEmpty]
    · simpa [normalizeEmpty, hS] using hx S

/-- Relabeling the ground set preserves submodularity. -/
private lemma submodular_relabel {γ β : Type*} [DecidableEq γ] [DecidableEq β]
    (e : γ ≃ β) (f : Finset γ → ℝ) (hf : Submodular f) :
    Submodular (fun S : Finset β ↦ f (e.symm.finsetCongr S)) := by
  rw [submodular_finset_iff] at hf ⊢
  intro S T
  simpa only [Equiv.finsetCongr_apply, Finset.map_inter, Finset.map_union] using
    hf (e.symm.finsetCongr S) (e.symm.finsetCongr T)

/-- The sorted identity-order greedy prefixes form a laminar family. -/
private lemma isLaminar_prefixes (n : ℕ) :
    Finset.IsLaminar
      (Finset.univ.image fun r : Fin n ↦ submodularGreedyPrefix n (r.1 + 1)) := by
  intro S T hS hT hST
  rcases Finset.mem_image.1 hS with ⟨r, -, rfl⟩
  rcases Finset.mem_image.1 hT with ⟨s, -, rfl⟩
  by_cases hrs : r.1 ≤ s.1
  · left
    intro j hj
    rw [mem_submodularGreedyPrefix_iff] at hj ⊢
    omega
  · right
    intro j hj
    rw [mem_submodularGreedyPrefix_iff] at hj ⊢
    omega

/-- The incidence vectors of the identity-order greedy prefix chain are
linearly independent. -/
private lemma linearIndependent_prefixIndicators (n : ℕ) :
    LinearIndependent ℝ
      (fun r : Fin n ↦ fun j ↦ if j ∈ submodularGreedyPrefix n (r.1 + 1) then (1 : ℝ) else 0) := by
  classical
  let v : Fin n → Fin n → ℝ :=
    fun r j ↦ if j ∈ submodularGreedyPrefix n (r.1 + 1) then (1 : ℝ) else 0
  have hmain :
      ∀ s : Finset (Fin n), ∀ a : Fin n → ℝ,
        (∀ i ∉ s, a i = 0) →
          Finset.sum s (fun i ↦ a i • v i) = 0 →
            ∀ i : Fin n, a i = 0 := by
    intro s
    refine Finset.strongInductionOn s ?_
    intro s IH a ha hsum i
    by_cases hs : s = ∅
    · -- Outside the empty support all coefficients already vanish.
      exact ha i (hs ▸ by simp)
    · have hs_nonempty : s.Nonempty := Finset.nonempty_iff_ne_empty.2 hs
      let m : Fin n := s.max' hs_nonempty
      have hm_mem : m ∈ s := Finset.max'_mem s hs_nonempty
      have hm_zero : a m = 0 := by
        -- Evaluating the dependence relation at the maximal coordinate isolates the top coefficient.
        have hAtFun : (Finset.sum s (fun j ↦ a j • v j)) m = 0 := by
          simpa using congrArg (fun z : Fin n → ℝ ↦ z m) hsum
        have hAt : Finset.sum s (fun j ↦ a j * v j m) = 0 := by
          simpa [Pi.smul_apply, smul_eq_mul] using hAtFun
        have hRest :
            Finset.sum (s.erase m) (fun j ↦ a j * v j m) = 0 := by
          refine Finset.sum_eq_zero ?_
          intro j hj
          have hjs : j ∈ s := Finset.mem_of_mem_erase hj
          have hjm : j ≠ m := Finset.ne_of_mem_erase hj
          have hjle : j ≤ m := Finset.le_max' s j hjs
          have hjlt : j < m := lt_of_le_of_ne hjle hjm
          have hm_not_mem : m ∉ submodularGreedyPrefix n (j.1 + 1) := by
            rw [mem_submodularGreedyPrefix_iff]
            omega
          have hm_not_le : ¬ m ≤ j := not_le_of_gt hjlt
          simp [v, mem_submodularGreedyPrefix_iff, hm_not_le]
        have hsplit :
            Finset.sum s (fun j ↦ a j * v j m) =
              a m * v m m + Finset.sum (s.erase m) (fun j ↦ a j * v j m) := by
          simpa [add_comm] using
            (Finset.sum_erase_add (s := s) (a := m) (f := fun j ↦ a j * v j m) hm_mem).symm
        have hm_coeff : a m * v m m = 0 := by
          rw [hsplit, hRest] at hAt
          simpa using hAt
        simpa [v, mem_submodularGreedyPrefix_iff] using hm_coeff
      have hEraseSupport : ∀ j ∉ s.erase m, a j = 0 := by
        intro j hj
        by_cases hjm : j = m
        · simpa [hjm] using hm_zero
        · exact ha j (by
            intro hjs
            exact hj (Finset.mem_erase.2 ⟨hjm, hjs⟩))
      have hEraseSum : Finset.sum (s.erase m) (fun j ↦ a j • v j) = 0 := by
        -- After the maximal coefficient vanishes, the same dependence relation remains on the erase.
        have hsum' := hsum
        rw [← Finset.insert_erase hm_mem, Finset.sum_insert (Finset.notMem_erase _ _)] at hsum'
        simpa [hm_zero] using hsum'
      by_cases him : i = m
      · simpa [him] using hm_zero
      · exact IH (s.erase m) (Finset.erase_ssubset hm_mem) a hEraseSupport hEraseSum i
  simpa [v] using ((linearIndependent_iff'').2 hmain)

/-- A full independent family of tight subset inequalities at a feasible point of a submodular
polyhedron can be replaced by a laminar family of tight inequalities with independent incidence
vectors. -/
lemma exists_laminar_tight_family_of_independent
    {α : Type} [Fintype α] [DecidableEq α]
    (f : Finset α → ℝ) (hf_submodular : Submodular f) {xbar : α → ℝ}
    (hxbar_mem : xbar ∈ submodularPolyhedron f) {T : α → Finset α}
    (hactive : ∀ i : α, (T i).sum xbar = f (T i))
    (hlinear :
      LinearIndependent ℝ (fun i : α ↦ fun j ↦ if j ∈ T i then (1 : ℝ) else 0)) :
    ∃ S : α → Finset α,
      Finset.IsLaminar (Finset.univ.image S) ∧
        (∀ i : α, (S i).sum xbar = f (S i)) ∧
          LinearIndependent ℝ (fun i : α ↦ fun j ↦ if j ∈ S i then (1 : ℝ) else 0) := by
  classical
  -- The row-sum objective exposes the point, and sorting the objective gives a chain of
  -- tight greedy prefixes.
  let c : α → ℝ := activeFamilyObjective T
  have hc_support :
      (∀ x : α → ℝ, x ∈ submodularPolyhedron f → c ⬝ᵥ x ≤ c ⬝ᵥ xbar) ∧
        (∀ x : α → ℝ, x ∈ submodularPolyhedron f → c ⬝ᵥ x = c ⬝ᵥ xbar → x = xbar) :=
    activeFamilyObjective_uniquely_maximizes f hxbar_mem hactive hlinear
  have hEmptyNonneg : 0 ≤ f ∅ := by
    simpa using hxbar_mem (∅ : Finset α)
  have hc_nonneg : ∀ j : α, 0 ≤ c j := by
    intro j
    -- The row-sum objective counts how many active sets contain `j`.
    unfold c activeFamilyObjective
    exact Finset.sum_nonneg fun i hi ↦ by
      by_cases hij : j ∈ T i <;> simp [hij]
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  let L : (α → ℝ) ≃ₗ[ℝ] (Fin (Fintype.card α) → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ e
  let f0 : Finset α → ℝ := normalizeEmpty f
  have hf0_sub : Submodular f0 := submodular_normalizeEmpty f hf_submodular hEmptyNonneg
  have hxbar_f0 : xbar ∈ submodularPolyhedron f0 := by
    exact (mem_normalizeEmpty_iff f hEmptyNonneg).2 hxbar_mem
  let fFin : Finset (Fin (Fintype.card α)) → ℝ := fun S ↦ f0 (e.finsetCongr S)
  have hfFin_sub : Submodular fFin := by
    -- The greedy construction is carried out only after this one-time transport to `Fin`.
    simpa [fFin, f0] using submodular_relabel e.symm f0 hf0_sub
  have hxbarFin_mem : L xbar ∈ submodularPolyhedron fFin := by
    rw [mem_submodularPolyhedron_iff]
    intro S
    -- Transport each subset inequality through the coordinate equivalence once.
    simpa [fFin, f0, L, LinearEquiv.funCongrLeft_apply, Finset.sum_map] using
      hxbar_f0 (e.finsetCongr S)
  let cFin : Fin (Fintype.card α) → ℝ := fun j ↦ c (e j)
  let σ : Equiv.Perm (Fin (Fintype.card α)) :=
    Tuple.sort (fun j ↦ OrderDual.toDual (cFin j))
  let cSorted : Fin (Fintype.card α) → ℝ := fun j ↦ cFin (σ j)
  have hSorted : Antitone cSorted := by
    simpa [cSorted, σ] using! Tuple.monotone_sort (fun j ↦ OrderDual.toDual (cFin j))
  have hSorted_nonneg : ∀ j : Fin (Fintype.card α), 0 ≤ cSorted j := by
    intro j
    simpa [cSorted, cFin] using hc_nonneg (e (σ j))
  let fSorted : Finset (Fin (Fintype.card α)) → ℝ := fun S ↦ fFin (σ.finsetCongr S)
  have hfSorted_sub : Submodular fSorted := by
    -- Sorting the objective is paired with the same permutation on the ground-set labels.
    simpa [fSorted, fFin] using submodular_relabel σ.symm fFin hfFin_sub
  let xSorted : Fin (Fintype.card α) → ℝ := fun j ↦ L xbar (σ j)
  have hfSorted_empty : fSorted ∅ = 0 := by
    -- The normalize-empty step survives both relabelings unchanged at the empty set.
    simp [fSorted, fFin, f0, normalizeEmpty, Equiv.finsetCongr_apply]
  have hxSorted_mem : xSorted ∈ submodularPolyhedron fSorted := by
    rw [mem_submodularPolyhedron_iff]
    intro S
    have hsum :
        Finset.sum (σ.finsetCongr S) (L xbar) = Finset.sum S xSorted := by
      simpa [xSorted, Function.comp] using (Finset.sum_map S σ.toEmbedding (L xbar))
    -- Move the already-proved `Fin`-world feasibility across the sorting permutation once.
    calc
      Finset.sum S xSorted = Finset.sum (σ.finsetCongr S) (L xbar) := hsum.symm
      _ ≤ fFin (σ.finsetCongr S) := hxbarFin_mem (σ.finsetCongr S)
      _ = fSorted S := rfl
  let g : Fin (Fintype.card α) → ℝ := fun j ↦
    fSorted (submodularGreedyPrefix (Fintype.card α) (j.1 + 1)) -
      fSorted (submodularGreedyPrefix (Fintype.card α) j.1)
  have hg_prefix :
      ∀ r : ℕ, ∀ hr : r ≤ Fintype.card α,
        Finset.sum (submodularGreedyPrefix (Fintype.card α) r) g =
          fSorted (submodularGreedyPrefix (Fintype.card α) r) := by
    intro r hr
    -- This is the canonical prefix-tightness identity for the sorted greedy vector.
    simpa [g] using sum_greedyIncrements_prefix fSorted hfSorted_empty r hr
  let prefixFamily : Fin (Fintype.card α) → Finset α := fun r ↦
    e.finsetCongr (σ.finsetCongr (submodularGreedyPrefix (Fintype.card α) (r.1 + 1)))
  let π : α ≃ Fin (Fintype.card α) := (Fintype.equivFin α).trans σ.symm
  let xGreedyFin : Fin (Fintype.card α) → ℝ := fun j ↦ g (σ.symm j)
  let xGreedyOrig : α → ℝ := L.symm xGreedyFin
  have hg_mem : g ∈ submodularPolyhedron fSorted := by
    -- The remaining greedy candidate is feasible by the standard diminishing-returns induction.
    simpa [g] using
      greedyPoint_mem fSorted hfSorted_sub hfSorted_empty
  have hgreedy_opt : cSorted ⬝ᵥ xSorted ≤ cSorted ⬝ᵥ g := by
    -- Prefix domination plus Abel summation compares the exposed point to the greedy point.
    refine dotProduct_le_of_prefixDominance cSorted xSorted g hSorted hSorted_nonneg ?_
    intro r hr
    calc
      Finset.sum (submodularGreedyPrefix (Fintype.card α) r) xSorted ≤
          fSorted (submodularGreedyPrefix (Fintype.card α) r) :=
        hxSorted_mem (submodularGreedyPrefix (Fintype.card α) r)
      _ = Finset.sum (submodularGreedyPrefix (Fintype.card α) r) g := (hg_prefix r hr).symm
  have hxGreedyFin_mem : xGreedyFin ∈ submodularPolyhedron fFin := by
    rw [mem_submodularPolyhedron_iff]
    intro S
    have hsum :
        Finset.sum (σ.symm.finsetCongr S) g = Finset.sum S xGreedyFin := by
      simpa [xGreedyFin, Function.comp] using (Finset.sum_map S σ.symm.toEmbedding g)
    -- Undo the sorting permutation once to return to the unsorted `Fin` coordinates.
    calc
      Finset.sum S xGreedyFin = Finset.sum (σ.symm.finsetCongr S) g := hsum.symm
      _ ≤ fSorted (σ.symm.finsetCongr S) := hg_mem (σ.symm.finsetCongr S)
      _ = fFin S := congrArg fFin (σ.finsetCongr.apply_symm_apply S)
  have hxGreedyOrig_f0 : xGreedyOrig ∈ submodularPolyhedron f0 := by
    rw [mem_submodularPolyhedron_iff]
    intro S
    have hsum :
        Finset.sum (e.symm.finsetCongr S) xGreedyFin = Finset.sum S xGreedyOrig := by
      calc
        Finset.sum (e.symm.finsetCongr S) xGreedyFin =
            Finset.sum S (fun a ↦ xGreedyFin (e.symm a)) := by
              simpa using Finset.sum_map S e.symm.toEmbedding xGreedyFin
        _ = Finset.sum S xGreedyOrig := by
              refine Finset.sum_congr rfl ?_
              intro a _
              simp only [xGreedyOrig, L, LinearEquiv.funCongrLeft_symm,
                LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
    -- Undo the original `Fin`-labeling transport once to return to the ground type `α`.
    calc
      Finset.sum S xGreedyOrig = Finset.sum (e.symm.finsetCongr S) xGreedyFin := hsum.symm
      _ ≤ fFin (e.symm.finsetCongr S) := hxGreedyFin_mem (e.symm.finsetCongr S)
      _ = f0 S := congrArg f0 (e.finsetCongr.apply_symm_apply S)
  have hxGreedyOrig_mem : xGreedyOrig ∈ submodularPolyhedron f := by
    exact (mem_normalizeEmpty_iff f hEmptyNonneg).1 hxGreedyOrig_f0
  have hxbarValue : c ⬝ᵥ xbar = cSorted ⬝ᵥ xSorted := by
    -- Reindex the exposed objective first to `Fin`, then into sorted order.
    calc
      c ⬝ᵥ xbar = ∑ a, c a * xbar a := by
        simp [dotProduct]
      _ = ∑ a, cFin (e.symm a) * L xbar (e.symm a) := by
            refine Finset.sum_congr rfl ?_
            intro a ha
            simp [cFin, L, LinearEquiv.funCongrLeft_apply]
      _ = ∑ j : Fin (Fintype.card α), cFin j * L xbar j := by
            simpa using (Equiv.sum_comp (e := e.symm) (g := fun j : Fin (Fintype.card α) ↦
              cFin j * L xbar j))
      _ = ∑ j : Fin (Fintype.card α), cFin (σ j) * L xbar (σ j) := by
            symm
            simpa using (Equiv.sum_comp (e := σ) (g := fun j : Fin (Fintype.card α) ↦
              cFin j * L xbar j))
      _ = cSorted ⬝ᵥ xSorted := by
            simp [dotProduct, cSorted, xSorted]
  have hxGreedyValue : c ⬝ᵥ xGreedyOrig = cSorted ⬝ᵥ g := by
    -- The same two reindexings identify the transported greedy point with its sorted coordinates.
    calc
      c ⬝ᵥ xGreedyOrig = ∑ a, c a * xGreedyOrig a := by
        simp [dotProduct]
      _ = ∑ a, cFin (e.symm a) * xGreedyFin (e.symm a) := by
            refine Finset.sum_congr rfl ?_
            intro a ha
            simp [cFin, xGreedyOrig, xGreedyFin, L, LinearEquiv.funCongrLeft_apply]
      _ = ∑ j : Fin (Fintype.card α), cFin j * xGreedyFin j := by
            simpa using (Equiv.sum_comp (e := e.symm) (g := fun j : Fin (Fintype.card α) ↦
              cFin j * xGreedyFin j))
      _ = ∑ j : Fin (Fintype.card α), cFin (σ j) * xGreedyFin (σ j) := by
            symm
            simpa using (Equiv.sum_comp (e := σ) (g := fun j : Fin (Fintype.card α) ↦
              cFin j * xGreedyFin j))
      _ = cSorted ⬝ᵥ g := by
            simp [dotProduct, cSorted, xGreedyFin]
  have hxbar_le_greedy : c ⬝ᵥ xbar ≤ c ⬝ᵥ xGreedyOrig := by
    -- The sorted greedy optimality gives the reverse inequality needed for uniqueness.
    calc
      c ⬝ᵥ xbar = cSorted ⬝ᵥ xSorted := hxbarValue
      _ ≤ cSorted ⬝ᵥ g := hgreedy_opt
      _ = c ⬝ᵥ xGreedyOrig := hxGreedyValue.symm
  have hgreedy_eq_obj : c ⬝ᵥ xGreedyOrig = c ⬝ᵥ xbar := by
    exact le_antisymm (hc_support.1 _ hxGreedyOrig_mem) hxbar_le_greedy
  have hxGreedy_eq : xGreedyOrig = xbar := by
    exact hc_support.2 _ hxGreedyOrig_mem hgreedy_eq_obj
  have hprefixFamily_active :
      ∀ r : Fin (Fintype.card α), (prefixFamily r).sum xbar = f (prefixFamily r) := by
    intro r
    have hmem : e (σ r) ∈ prefixFamily r := by
      simp [prefixFamily, mem_submodularGreedyPrefix_iff]
    have hne : prefixFamily r ≠ ∅ := Finset.ne_empty_of_mem hmem
    have hsumE :
        Finset.sum (prefixFamily r) xGreedyOrig =
          Finset.sum
            (σ.finsetCongr (submodularGreedyPrefix (Fintype.card α) (r.1 + 1))) xGreedyFin := by
      calc
        Finset.sum (prefixFamily r) xGreedyOrig =
            Finset.sum
              (σ.finsetCongr (submodularGreedyPrefix (Fintype.card α) (r.1 + 1)))
              (fun j ↦ xGreedyOrig (e j)) := by
                simpa [prefixFamily] using
                  Finset.sum_map (σ.finsetCongr (submodularGreedyPrefix (Fintype.card α) (r.1 + 1)))
                    e.toEmbedding xGreedyOrig
        _ = Finset.sum
              (σ.finsetCongr (submodularGreedyPrefix (Fintype.card α) (r.1 + 1))) xGreedyFin := by
                refine Finset.sum_congr rfl ?_
                intro j hj
                simp [xGreedyOrig, xGreedyFin, L, LinearEquiv.funCongrLeft_apply]
    have hsumσ :
        Finset.sum
            (σ.finsetCongr (submodularGreedyPrefix (Fintype.card α) (r.1 + 1))) xGreedyFin =
          Finset.sum (submodularGreedyPrefix (Fintype.card α) (r.1 + 1)) g := by
      calc
        Finset.sum
            (σ.finsetCongr (submodularGreedyPrefix (Fintype.card α) (r.1 + 1))) xGreedyFin =
          Finset.sum (submodularGreedyPrefix (Fintype.card α) (r.1 + 1))
            (fun j ↦ xGreedyFin (σ j)) := by
              simpa using
                Finset.sum_map (submodularGreedyPrefix (Fintype.card α) (r.1 + 1))
                  σ.toEmbedding xGreedyFin
        _ = Finset.sum (submodularGreedyPrefix (Fintype.card α) (r.1 + 1)) g := by
              refine Finset.sum_congr rfl ?_
              intro j hj
              simp [xGreedyFin]
    -- The transported greedy point is tight on every transported prefix set.
    calc
      (prefixFamily r).sum xbar = (prefixFamily r).sum xGreedyOrig := by
        simp [hxGreedy_eq]
      _ = Finset.sum (submodularGreedyPrefix (Fintype.card α) (r.1 + 1)) g := by
            rw [hsumE, hsumσ]
      _ = fSorted (submodularGreedyPrefix (Fintype.card α) (r.1 + 1)) := by
            exact hg_prefix (r.1 + 1) (Nat.succ_le_of_lt r.2)
      _ = f0 (prefixFamily r) := rfl
      _ = f (prefixFamily r) := normalizeEmpty_of_ne_empty f hne
  have hLaminarPrefix : Finset.IsLaminar (Finset.univ.image prefixFamily) := by
    -- The canonical prefix chain stays laminar under the sorting permutation and ground-set
    -- relabeling.
    simpa [prefixFamily, Finset.image_image] using!
      (Finset.IsLaminar.image_finsetCongr e <|
        Finset.IsLaminar.image_finsetCongr σ <|
          isLaminar_prefixes (Fintype.card α))
  have hlinearPrefixFin :
      LinearIndependent ℝ
        (fun r : Fin (Fintype.card α) ↦
          fun j ↦ if j ∈ submodularGreedyPrefix (Fintype.card α) (r.1 + 1) then (1 : ℝ) else 0) :=
    linearIndependent_prefixIndicators (Fintype.card α)
  have hlinearPrefixSorted :
      LinearIndependent ℝ
        (fun r : Fin (Fintype.card α) ↦
          fun j ↦ if j ∈ σ.finsetCongr
            (submodularGreedyPrefix (Fintype.card α) (r.1 + 1)) then (1 : ℝ) else 0) := by
    let Lσ : (Fin (Fintype.card α) → ℝ) ≃ₗ[ℝ] (Fin (Fintype.card α) → ℝ) :=
      LinearEquiv.funCongrLeft ℝ ℝ σ.symm
    have hmap := hlinearPrefixFin.map' Lσ.toLinearMap (by simp)
    -- Relabeling the coordinates by `σ` is a linear equivalence of the ambient function space.
    simpa [Lσ, LinearEquiv.funCongrLeft_apply, Equiv.finsetCongr_apply] using! hmap
  have hlinearPrefix :
      LinearIndependent ℝ
        (fun r : Fin (Fintype.card α) ↦
          fun a ↦ if a ∈ prefixFamily r then (1 : ℝ) else 0) := by
    have hmap := hlinearPrefixSorted.map' L.symm.toLinearMap (by simp)
    -- Relabeling the coordinates by `e` transports the same independent chain to `α`.
    simpa [prefixFamily, L, LinearEquiv.funCongrLeft_apply, Equiv.finsetCongr_apply] using! hmap
  let S : α → Finset α := fun a ↦ prefixFamily (π a)
  have himageS : Finset.univ.image S = Finset.univ.image prefixFamily := by
    apply Finset.ext
    intro U
    constructor
    · intro hU
      rcases Finset.mem_image.1 hU with ⟨a, _, rfl⟩
      exact Finset.mem_image.2 ⟨π a, Finset.mem_univ _, rfl⟩
    · intro hU
      rcases Finset.mem_image.1 hU with ⟨r, _, rfl⟩
      exact Finset.mem_image.2 ⟨π.symm r, Finset.mem_univ _, by simp [S, π]⟩
  have hactiveS : ∀ a : α, (S a).sum xbar = f (S a) := by
    intro a
    simpa [S] using hprefixFamily_active (π a)
  have hlinearS :
      LinearIndependent ℝ (fun a : α ↦ fun j ↦ if j ∈ S a then (1 : ℝ) else 0) := by
    -- Reindex the independent prefix chain by the sorted position of each ground element.
    simpa [S, π] using! hlinearPrefix.comp π π.injective
  refine ⟨S, ?_, hactiveS, hlinearS⟩
  simpa [himageS] using hLaminarPrefix

/-- If `x̄` is a vertex of the submodular polyhedron
`P = {x ∈ ℝ^α | ∑_{j ∈ S} x_j ≤ f(S) for all S ⊆ α}` of a submodular function `f` on a finite
ground type `α`, then there are `|α|` active inequalities whose coefficient vectors are linearly
independent and whose defining subsets form a laminar family. -/
theorem exists_laminar_tight_family_of_extremePoint
    {α : Type} [Fintype α] [DecidableEq α]
    (f : Finset α → ℝ)
    (hf_submodular : Submodular f)
    {xbar : α → ℝ}
    (hxbar_vertex : xbar ∈ (submodularPolyhedron f).extremePoints ℝ) :
    ∃ S : α → Finset α,
      Finset.IsLaminar (Finset.univ.image S) ∧
        (∀ i : α, (S i).sum xbar = f (S i)) ∧
          LinearIndependent ℝ (fun i : α ↦ fun j ↦ if j ∈ S i then (1 : ℝ) else 0) := by
  have hxbar_mem : xbar ∈ submodularPolyhedron f := extremePoints_subset hxbar_vertex
  obtain ⟨T, hactive, hlinear⟩ := exists_independent_tight_family f hxbar_vertex
  simpa using
    exists_laminar_tight_family_of_independent
      f hf_submodular hxbar_mem hactive hlinear

end SubmodularPolyhedron
