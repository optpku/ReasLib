/-
Copyright (c) 2024 Shengyang Xu, Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shengyang Xu, Chenyi Li
-/
module
public import ReasLib.Geometry.Convex.Cone.Closed
public import Mathlib.Analysis.Convex.Cone.Dual
public import Mathlib.RingTheory.Finiteness.Basic

/-! Finite mixed-coefficient Farkas alternative in a real locally convex space.
The source Euclidean argument is reorganized through canonical finite generation
and proper-cone separation; Riesz representation is only needed by source adapters. -/
@[expose] public section
noncomputable section
open Set Finset

private lemma mixed_coefficients_eq_sup {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [AddCommGroup E] [Module ℝ E] (a : ι → E) (b : κ → E) :
    {z | ∃lam : ι → ℝ, ∃mu : κ → ℝ, (∀i, 0 ≤ mu i) ∧
      z = ∑i, lam i • a i + ∑i, mu i • b i} =
    (((Submodule.span ℝ (Set.range a)).restrictScalars {r : ℝ // 0 ≤ r} ⊔
      PointedCone.hull ℝ (Set.range b) : PointedCone ℝ E) : Set E) := by
  ext z
  change _ ↔ z ∈ ((Submodule.span ℝ (Set.range a)).restrictScalars {r : ℝ // 0 ≤ r} ⊔
    Submodule.span {r : ℝ // 0 ≤ r} (Set.range b))
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨lam, mu, hm, rfl⟩
    refine ⟨∑i, lam i • a i, ?_, ∑i, mu i • b i, ?_, rfl⟩
    · change (∑i, lam i • a i) ∈ Submodule.span ℝ (Set.range a)
      exact (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨lam, rfl⟩
    · change (∑i, mu i • b i) ∈ Submodule.span {r : ℝ // 0 ≤ r} (Set.range b)
      exact (Submodule.mem_span_range_iff_exists_fun {r : ℝ // 0 ≤ r}).mpr
        ⟨fun i => (⟨mu i, hm i⟩ : {r : ℝ // 0 ≤ r}), rfl⟩
  · rintro ⟨u, hu, v, hv, he⟩
    change u ∈ Submodule.span ℝ (Set.range a) at hu
    change v ∈ Submodule.span {r : ℝ // 0 ≤ r} (Set.range b) at hv
    obtain ⟨lam, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hu
    obtain ⟨mu, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun {r : ℝ // 0 ≤ r}).mp hv
    exact ⟨lam, fun i => (mu i : ℝ), fun i => (mu i).property, he.symm⟩


/-- A finite combination with unrestricted and nonnegative real coefficients exists
exactly when no continuous linear functional vanishes on the unrestricted family,
is nonnegative on the conic family, and is strictly negative at the proposed combination.
The ambient space need not be normed, complete, or finite dimensional. -/
theorem farkas_lemma_mixed {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [T2Space E] [LocallyConvexSpace ℝ E]
    (a : ι → E) (b : κ → E) (c : E) :
    (∃lam : ι → ℝ, ∃mu : κ → ℝ, (∀i, 0 ≤ mu i) ∧
      c = ∑i, lam i • a i + ∑i, mu i • b i) ↔
    ¬∃φ : StrongDual ℝ E, (∀i, φ (a i) = 0) ∧ (∀i, 0 ≤ φ (b i)) ∧ φ c < 0 := by
  classical
  constructor
  · rintro ⟨lam, mu, hm, hc⟩ ⟨φ, ha, hb, hn⟩
    have hnonneg : 0 ≤ φ c := by
      rw [hc, map_add, map_sum, map_sum]
      simp only [map_smul, ha, smul_zero, Finset.sum_const_zero, zero_add]
      exact Finset.sum_nonneg (fun i _ => mul_nonneg (hm i) (hb i))
    exact (not_lt_of_ge hnonneg) hn
  · intro hnone
    let A := Submodule.span ℝ (Set.range a)
    let B := PointedCone.hull ℝ (Set.range b)
    let S : PointedCone ℝ E := A.restrictScalars {r : ℝ // 0 ≤ r} ⊔ B
    have hA : A.FG := Submodule.fg_span (Set.finite_range _)
    have hB : B.FG := Submodule.fg_span (Set.finite_range _)
    have hS : S.FG := (hA.restrictScalars (R := {r : ℝ // 0 ≤ r})).sup hB
    obtain ⟨N, v, hv⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hS
    have hclosed : IsClosed (S : Set E) := by
      have hvclosed := PointedCone.isClosed_hull_finset_image (Finset.univ : Finset (Fin N)) v
      simpa only [Finset.coe_univ, Set.image_univ, PointedCone.hull, hv] using hvclosed
    have hAS : A.restrictScalars {r : ℝ // 0 ≤ r} ≤ S := le_sup_left
    have hBS : B ≤ S := le_sup_right
    let C : ProperCone ℝ E := ⟨S, hclosed⟩
    have hcS : c ∈ S := by
      by_contra hc
      obtain ⟨φ, hφ, hn⟩ := C.hyperplane_separation_point hc
      apply hnone
      refine ⟨φ, ?_, ?_, hn⟩
      · intro i
        have hai : a i ∈ A := Submodule.subset_span (Set.mem_range_self i)
        have hp : 0 ≤ φ (a i) := hφ _ (hAS hai)
        have hn : 0 ≤ φ (-(a i)) := hφ _ (hAS (A.neg_mem hai))
        rw [map_neg] at hn
        exact le_antisymm (by linarith) hp
      · intro i
        exact hφ _ (hBS (Submodule.subset_span (Set.mem_range_self i)))
    have he := mixed_coefficients_eq_sup a b
    have hh : c ∈ {z | ∃lam : ι → ℝ, ∃mu : κ → ℝ, (∀i, 0 ≤ mu i) ∧
      z = ∑i, lam i • a i + ∑i, mu i • b i} := by
      rw [he]
      exact hcS
    exact hh
