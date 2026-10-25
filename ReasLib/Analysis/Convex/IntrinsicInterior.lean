/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Intrinsic interior and convex combinations -/

universe u v

open AffineSubspace Set Topology

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A point belongs to the intrinsic interior of a set if and only if it belongs to the
affine span of the set and some positive closed ball about the point, intersected with that
affine span, is contained in the set. -/
public theorem mem_intrinsicInterior_iff_closedBall_inter_affineSpan_subset {s : Set E} {x : E} :
    x ∈ intrinsicInterior ℝ s ↔
      x ∈ affineSpan ℝ s ∧
        ∃ ε > 0, Metric.closedBall x ε ∩ affineSpan ℝ s ⊆ s := by
  constructor
  · intro hx
    rcases mem_intrinsicInterior.1 hx with ⟨y, hy, rfl⟩
    rcases Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hy) with ⟨ε, hε, hεs⟩
    refine ⟨y.property, ε / 2, half_pos hε, ?_⟩
    intro z hz
    exact hεs <| Metric.closedBall_subset_ball (half_lt_self hε) <| by
      change (⟨z, hz.2⟩ : affineSpan ℝ s) ∈ Metric.closedBall y (ε / 2)
      simpa using hz.1
  · rintro ⟨hx, ε, hε, hεs⟩
    refine mem_intrinsicInterior.2 ?_
    refine ⟨⟨x, hx⟩, ?_, rfl⟩
    refine mem_interior_iff_mem_nhds.2 <|
      Filter.mem_of_superset (Metric.closedBall_mem_nhds _ hε) fun y hy ↦
        hεs <| by
          refine ⟨?_, y.property⟩
          simpa using hy

end

namespace Convex

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If a convex set contains a point of its relative interior and a point of its closure, then
for `0 < t ≤ 1` the combination `t • x + (1 - t) • y` again lies in the relative interior. -/
public theorem combo_intrinsicInterior_closure_mem_intrinsicInterior [FiniteDimensional ℝ E]
    {C : Set E} (hC : Convex ℝ C)
    {x y : E} (hx : x ∈ intrinsicInterior ℝ C) (hy : y ∈ closure C) {t : ℝ}
    (ht_pos : 0 < t) (ht_le_one : t ≤ 1) :
    t • x + (1 - t) • y ∈ intrinsicInterior ℝ C := by
  let A : Set (affineSpan ℝ C) := (↑) ⁻¹' C
  rcases mem_intrinsicInterior.1 hx with ⟨x', hx', rfl⟩
  have hy' : y ∈ intrinsicClosure ℝ C := by
    simpa using hy
  rcases mem_intrinsicClosure.1 hy' with ⟨y', hy'cl, rfl⟩
  -- Local instance justification (proof-local temporary data): y' : affineSpan ℝ C (extracted above from intrinsic-closure membership) witnesses the affine span's nonemptiness, supplying the torsor instance that AffineSubspace.toNormedAddTorsor requires for the constVSub application below.
  haveI : Nonempty (affineSpan ℝ C) := ⟨y'⟩
  let φ := AffineIsometryEquiv.constVSub ℝ y'
  let T := φ '' A
  have hTpre : Convex ℝ (φ.symm ⁻¹' A) := by
    simpa [A, Function.comp_def] using
      hC.affine_preimage (((affineSpan ℝ C).subtype.comp φ.symm.toAffineEquiv.toAffineMap))
  have hT_eq : T = φ.symm ⁻¹' A := by
    simpa [T] using (φ.toEquiv.image_eq_preimage_symm A)
  have hT : Convex ℝ T := by
    rw [hT_eq]
    exact hTpre
  have hinterior : φ '' interior A = interior T := by
    simpa [T] using (φ.toHomeomorph.image_interior A)
  have hclosure : φ '' closure A = closure T := by
    simpa [T] using (φ.toHomeomorph.image_closure A)
  have hxT : φ x' ∈ interior T := by
    rw [← hinterior]
    exact ⟨x', hx', rfl⟩
  have hyT : φ y' ∈ closure T := by
    rw [← hclosure]
    exact ⟨y', hy'cl, rfl⟩
  have hzT : t • φ x' + (1 - t) • φ y' ∈ interior T :=
    hT.combo_interior_closure_mem_interior hxT hyT ht_pos (sub_nonneg.mpr ht_le_one) (by ring)
  have hzLine : (AffineMap.lineMap (φ y') (φ x')) t ∈ interior T := by
    simpa [AffineMap.lineMap_apply_module, add_comm, add_left_comm, add_assoc] using hzT
  have hzA : (AffineMap.lineMap y' x') t ∈ interior A := by
    have hzT' : φ ((AffineMap.lineMap y' x') t) ∈ interior T := by
      change φ.toAffineEquiv ((AffineMap.lineMap y' x') t) ∈ interior T
      rw [φ.toAffineEquiv.apply_lineMap y' x' t]
      exact hzLine
    rw [← hinterior] at hzT'
    simpa using hzT'
  refine mem_intrinsicInterior.2 ?_
  refine ⟨(AffineMap.lineMap y' x') t, hzA, ?_⟩
  calc
    ((AffineMap.lineMap y' x') t : E) = AffineMap.lineMap (y' : E) (x' : E) t := rfl
    _ = t • (x' : E) + (1 - t) • (y' : E) := by
      simp [AffineMap.lineMap_apply_module, add_comm]

end Convex

@[expose] public section

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type v}

/-- A point in the intrinsic interiors of two sets belongs to the intrinsic interior of their
intersection. -/
theorem mem_intrinsicInterior_inter
    {S T : Set E} {x : E}
    (hxS : x ∈ intrinsicInterior ℝ S)
    (hxT : x ∈ intrinsicInterior ℝ T) :
    x ∈ intrinsicInterior ℝ (S ∩ T) := by
  rcases (mem_intrinsicInterior_iff_closedBall_inter_affineSpan_subset).1 hxS with
    ⟨_, εS, hεS, hS⟩
  rcases (mem_intrinsicInterior_iff_closedBall_inter_affineSpan_subset).1 hxT with
    ⟨_, εT, hεT, hT⟩
  refine (mem_intrinsicInterior_iff_closedBall_inter_affineSpan_subset).2 ?_
  refine ⟨subset_affineSpan ℝ (S ∩ T) ⟨intrinsicInterior_subset hxS, intrinsicInterior_subset hxT⟩,
    min εS εT, lt_min hεS hεT, ?_⟩
  intro y hy
  have hySaff : y ∈ affineSpan ℝ S := by
    exact affineSpan_mono ℝ (fun _ hz ↦ hz.1) hy.2
  have hyTaff : y ∈ affineSpan ℝ T := by
    exact affineSpan_mono ℝ (fun _ hz ↦ hz.2) hy.2
  refine ⟨?_, ?_⟩
  · exact hS ⟨Metric.closedBall_subset_closedBall (min_le_left _ _) hy.1, hySaff⟩
  · exact hT ⟨Metric.closedBall_subset_closedBall (min_le_right _ _) hy.1, hyTaff⟩

/-- A point in the intrinsic interior of each set in a finite family belongs to the intrinsic
interior of their intersection. -/
theorem mem_intrinsicInterior_iInter_finset_of_forall
    (S : ι → Set E) (s : Finset ι) {x : E}
    (hx : ∀ i ∈ s, x ∈ intrinsicInterior ℝ (S i)) :
    x ∈ intrinsicInterior ℝ (⋂ i ∈ s, S i) := by
  classical
  revert hx
  refine Finset.induction_on s ?_ ?_
  · intro hx
    simp
  · intro i s hi ih hx
    have hx_i : x ∈ intrinsicInterior ℝ (S i) :=
      hx i (Finset.mem_insert_self i s)
    have hx_s : x ∈ intrinsicInterior ℝ (⋂ j ∈ s, S j) := by
      apply ih
      intro j hj
      exact hx j (Finset.mem_insert_of_mem hj)
    simpa [hi, Set.mem_iInter] using mem_intrinsicInterior_inter hx_i hx_s

end
