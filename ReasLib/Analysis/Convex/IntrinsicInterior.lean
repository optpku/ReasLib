/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith
import ReasLib.Analysis.Convex.Segment
import ReasLib.Order.FiniteFamily
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Pi
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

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
      simpa using! hz.1
  · rintro ⟨hx, ε, hε, hεs⟩
    refine mem_intrinsicInterior.2 ?_
    refine ⟨⟨x, hx⟩, ?_, rfl⟩
    refine mem_interior_iff_mem_nhds.2 <|
      Filter.mem_of_superset (Metric.closedBall_mem_nhds _ hε) fun y hy ↦
        hεs <| by
          refine ⟨?_, y.property⟩
          simpa using! hy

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
    simpa [A, Function.comp_def] using!
      hC.affine_preimage (((affineSpan ℝ C).subtype.comp φ.symm.toAffineEquiv.toAffineMap))
  have hT_eq : T = φ.symm ⁻¹' A := by
    simpa [T] using! (φ.toEquiv.image_eq_preimage_symm A)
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

section IntrinsicInterior

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {C D : Set E} {x y : E}

private theorem lineMap_mem_intrinsicInterior_of_mem_Ico [FiniteDimensional ℝ E]
    (hC : Convex ℝ C) (hx : x ∈ intrinsicInterior ℝ C) (hy : y ∈ closure C)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    AffineMap.lineMap x y t ∈ intrinsicInterior ℝ C := by
  simpa [AffineMap.lineMap_apply_module] using
    hC.combo_intrinsicInterior_closure_mem_intrinsicInterior hx hy (sub_pos.mpr ht.2)
      (sub_le_self 1 ht.1)

/-- The intrinsic interior of a convex set in a finite-dimensional real normed space
is convex. -/
theorem Convex.intrinsicInterior [FiniteDimensional ℝ E] (hC : Convex ℝ C) :
    Convex ℝ (_root_.intrinsicInterior ℝ C) := by
  refine convex_iff_segment_subset.2 ?_
  intro x hx y hy z hz
  rw [segment_eq_image_lineMap] at hz
  rcases hz with ⟨t, ht, rfl⟩
  rcases eq_or_lt_of_le ht.2 with rfl | ht₁
  · simpa using hy
  · exact lineMap_mem_intrinsicInterior_of_mem_Ico hC hx
      (subset_closure (intrinsicInterior_subset hy)) ⟨ht.1, ht₁⟩

private theorem exists_pos_add_smul_mem_closedBall (x v : E) {r : ℝ} (hr : 0 < r) :
    ∃ t : ℝ, 0 < t ∧ x + t • v ∈ Metric.closedBall x r := by
  let t := r / (‖v‖ + 1)
  have hd : 0 < ‖v‖ + 1 := by positivity
  have ht : 0 < t := div_pos hr hd
  refine ⟨t, ht, ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos ht]
  calc
    t * ‖v‖ ≤ t * (‖v‖ + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ht.le
    _ = r := div_mul_cancel₀ r hd.ne'

/-- In finite dimension, a convex set and its intrinsic interior have the same affine
span, including for the empty set. -/
theorem Convex.affineSpan_intrinsicInterior [FiniteDimensional ℝ E] (hC : Convex ℝ C) :
    affineSpan ℝ (_root_.intrinsicInterior ℝ C) = affineSpan ℝ C := by
  apply le_antisymm (affineSpan_mono ℝ intrinsicInterior_subset)
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨x, hx⟩ := Set.Nonempty.intrinsicInterior hC hne
  obtain ⟨hxA, r, hr, hball⟩ := mem_intrinsicInterior_iff_closedBall_inter_affineSpan_subset.1 hx
  intro y hy
  obtain ⟨t, ht, hty⟩ := exists_pos_add_smul_mem_closedBall x (y - x) (half_pos hr)
  let z := AffineMap.lineMap x y t
  have hzball : z ∈ Metric.closedBall x (r / 2) := by
    simpa [z, AffineMap.lineMap_apply_module', add_comm] using hty
  have hzA : z ∈ affineSpan ℝ C := AffineMap.lineMap_mem t hxA hy
  have hz : z ∈ _root_.intrinsicInterior ℝ C := by
    refine mem_intrinsicInterior_iff_closedBall_inter_affineSpan_subset.2
      ⟨hzA, r / 2, half_pos hr, fun w hw ↦ hball ⟨?_, hw.2⟩⟩
    have hwz := Metric.mem_closedBall.mp hw.1
    have hzx := Metric.mem_closedBall.mp hzball
    exact Metric.mem_closedBall.mpr ((dist_triangle w z x).trans (by linarith))
  have h := AffineMap.lineMap_mem t⁻¹
    (subset_affineSpan ℝ _ hx) (subset_affineSpan ℝ _ hz)
  simpa [z, AffineMap.lineMap_lineMap_right, inv_mul_cancel₀ ht.ne'] using h

/-- In finite dimension, taking the closure of any set can only enlarge its intrinsic
interior. -/
theorem intrinsicInterior_subset_intrinsicInterior_closure [FiniteDimensional ℝ E] :
    intrinsicInterior ℝ C ⊆ intrinsicInterior ℝ (closure C) := by
  have hspan : affineSpan ℝ (closure C) = affineSpan ℝ C := by
    rw [← intrinsicClosure_eq_closure (𝕜 := ℝ), affineSpan_intrinsicClosure]
  intro x hx
  rw [mem_intrinsicInterior_iff_closedBall_inter_affineSpan_subset, hspan]
  obtain ⟨hxA, r, hr, hball⟩ := mem_intrinsicInterior_iff_closedBall_inter_affineSpan_subset.1 hx
  exact ⟨hxA, r, hr, hball.trans subset_closure⟩

/-- From any base point in a set, the affine line through an intrinsic interior point
can be extended strictly past that point while staying in the set at the extended point. -/
theorem exists_lineMap_mem_of_mem_intrinsicInterior (hx : x ∈ intrinsicInterior ℝ C)
    (hy : y ∈ C) : ∃ t : ℝ, 1 < t ∧ AffineMap.lineMap y x t ∈ C := by
  obtain ⟨hxA, r, hr, hball⟩ := mem_intrinsicInterior_iff_closedBall_inter_affineSpan_subset.1 hx
  obtain ⟨t, ht, hstep⟩ := exists_pos_add_smul_mem_closedBall x (x - y) hr
  refine ⟨1 + t, lt_add_of_pos_right 1 ht, hball ⟨?_, ?_⟩⟩
  · have hline : AffineMap.lineMap y x (1 + t) = x + t • (x - y) := by
      rw [AffineMap.lineMap_apply_module', add_smul, one_smul]
      abel
    rwa [hline]
  · exact AffineMap.lineMap_mem _ (subset_affineSpan ℝ C hy) hxA

private theorem mem_intrinsicInterior_of_lineMap_mem_closure [FiniteDimensional ℝ E]
    (hC : Convex ℝ C) (hx : x ∈ intrinsicInterior ℝ C) {t : ℝ} (ht : 1 < t)
    (h : AffineMap.lineMap x y t ∈ closure C) : y ∈ intrinsicInterior ℝ C := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hmem := lineMap_mem_intrinsicInterior_of_mem_Ico hC hx h
    (t := t⁻¹) ⟨(inv_pos.mpr ht0).le, inv_lt_one_of_one_lt₀ ht⟩
  simpa [AffineMap.lineMap_lineMap_right, inv_mul_cancel₀ ht0.ne'] using hmem

/-- A convex set in a finite-dimensional real normed space has the same intrinsic
interior as its closure. -/
theorem Convex.intrinsicInterior_closure [FiniteDimensional ℝ E] (hC : Convex ℝ C) :
    _root_.intrinsicInterior ℝ (closure C) = _root_.intrinsicInterior ℝ C := by
  refine subset_antisymm ?_ intrinsicInterior_subset_intrinsicInterior_closure
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨x, hx⟩ := Set.Nonempty.intrinsicInterior hC hne
  intro y hy
  obtain ⟨t, ht, hmem⟩ :=
    exists_lineMap_mem_of_mem_intrinsicInterior hy (subset_closure (intrinsicInterior_subset hx))
  exact mem_intrinsicInterior_of_lineMap_mem_closure hC hx ht hmem

/-- In a nonempty convex set in finite dimension, a point is in the intrinsic interior
exactly when the affine line from every point of the set through it extends past it
to a point of the set. -/
theorem Convex.mem_intrinsicInterior_iff_forall_exists_lineMap_mem [FiniteDimensional ℝ E]
    (hC : Convex ℝ C) (hne : C.Nonempty) :
    x ∈ _root_.intrinsicInterior ℝ C ↔ ∀ y ∈ C, ∃ t : ℝ, 1 < t ∧ AffineMap.lineMap y x t ∈ C := by
  refine ⟨fun hx _ hy ↦ exists_lineMap_mem_of_mem_intrinsicInterior hx hy, ?_⟩
  intro h
  obtain ⟨y, hy⟩ := Set.Nonempty.intrinsicInterior hC hne
  obtain ⟨t, ht, hmem⟩ := h y (intrinsicInterior_subset hy)
  exact mem_intrinsicInterior_of_lineMap_mem_closure hC hy ht (subset_closure hmem)

/-- If two sets have the same affine span and the first set is disjoint from the
intrinsic interior of the second, no intrinsic interior point of the first set is
in the closure of the intrinsic interior of the second. -/
theorem not_mem_closure_intrinsicInterior_of_disjoint
    (hx : x ∈ intrinsicInterior ℝ C) (hspan : affineSpan ℝ C = affineSpan ℝ D)
    (hdisj : Disjoint C (intrinsicInterior ℝ D)) :
    x ∉ closure (intrinsicInterior ℝ D) := by
  intro hxcl
  obtain ⟨_, r, hr, hball⟩ := mem_intrinsicInterior_iff_closedBall_inter_affineSpan_subset.1 hx
  obtain ⟨y, hy, hdist⟩ := (Metric.mem_closure_iff.mp hxcl) r hr
  have hyA : y ∈ affineSpan ℝ D := subset_affineSpan ℝ D (intrinsicInterior_subset hy)
  have hyA' : y ∈ affineSpan ℝ C := by rwa [hspan]
  exact Set.disjoint_left.mp hdisj
    (hball ⟨Metric.mem_closedBall.mpr (by simpa [dist_comm] using hdist.le), hyA'⟩) hy

private theorem mem_closure_of_lineMap_mem_Ico
    {S : Set E} (h : MapsTo (AffineMap.lineMap x y) (Ico (0 : ℝ) 1) S) : y ∈ closure S := by
  have hc : Continuous (AffineMap.lineMap x y : ℝ → E) := by
    exact (continuous_id.smul continuous_const).add continuous_const
  have h1 : (1 : ℝ) ∈ closure (Ico (0 : ℝ) 1) := by
    rw [closure_Ico zero_ne_one]
    exact ⟨zero_le_one, le_rfl⟩
  simpa using h.closure hc h1

/-- The intrinsic interior of a convex set is dense in its closure in finite dimension. -/
theorem Convex.closure_intrinsicInterior [FiniteDimensional ℝ E] (hC : Convex ℝ C) :
    closure (_root_.intrinsicInterior ℝ C) = closure C := by
  refine subset_antisymm (closure_mono intrinsicInterior_subset) ?_
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨x, hx⟩ := Set.Nonempty.intrinsicInterior hC hne
  intro y hy
  exact mem_closure_of_lineMap_mem_Ico (x := x)
    (fun _ ht ↦ lineMap_mem_intrinsicInterior_of_mem_Ico hC hx hy ht)

variable {ι : Type v}

/-- For a family of convex sets with a common intrinsic interior point, every point
in all the closures lies in the closure of the intersection of the intrinsic interiors. -/
theorem iInter_closure_subset_closure_iInter_intrinsicInterior [FiniteDimensional ℝ E]
    (C : ι → Set E) (hC : ∀ i, Convex ℝ (C i))
    (hri : (⋂ i, intrinsicInterior ℝ (C i)).Nonempty) :
    (⋂ i, closure (C i)) ⊆ closure (⋂ i, intrinsicInterior ℝ (C i)) := by
  obtain ⟨x, hx⟩ := hri
  intro y hy
  refine mem_closure_of_lineMap_mem_Ico (x := x) (fun _ ht ↦ mem_iInter.2 fun i ↦ ?_)
  exact lineMap_mem_intrinsicInterior_of_mem_Ico (hC i) (mem_iInter.1 hx i)
    (mem_iInter.1 hy i) ht

/-- For a finite family of convex sets, a line from a common member to a common
intrinsic interior point can be extended past that point into every set at once. -/
theorem exists_lineMap_mem_iInter_of_mem_intrinsicInterior [Finite ι]
    (C : ι → Set E) (hC : ∀ i, Convex ℝ (C i))
    (hx : x ∈ ⋂ i, C i) (hy : y ∈ ⋂ i, intrinsicInterior ℝ (C i)) :
    ∃ t : ℝ, 1 < t ∧ AffineMap.lineMap x y t ∈ ⋂ i, C i := by
  choose t ht hmem using (fun i ↦
    exists_lineMap_mem_of_mem_intrinsicInterior (mem_iInter.1 hy i) (mem_iInter.1 hx i))
  obtain ⟨δ, hδ, _, hle⟩ := Finite.exists_pos_le (1 : ℝ) (fun i ↦ t i - 1)
    zero_lt_one (fun i ↦ sub_pos.mpr (ht i))
  refine ⟨1 + δ, lt_add_of_pos_right 1 hδ, mem_iInter.2 fun i ↦ ?_⟩
  exact (hC i).lineMap_mem_of_one_le_of_le (intrinsicInterior_subset (mem_iInter.1 hy i))
    (ht i) (le_add_of_nonneg_right hδ.le) (by linarith [hle i]) (hmem i)

/-- Closure commutes with arbitrary intersections of convex sets sharing a point in
all their intrinsic interiors in a finite-dimensional real normed space. -/
theorem closure_iInter_eq_iInter_closure_of_common_intrinsicInterior [FiniteDimensional ℝ E]
    (C : ι → Set E) (hC : ∀ i, Convex ℝ (C i))
    (hri : (⋂ i, intrinsicInterior ℝ (C i)).Nonempty) :
    closure (⋂ i, C i) = ⋂ i, closure (C i) := by
  refine subset_antisymm (subset_iInter fun i ↦ closure_mono (iInter_subset C i)) ?_
  exact (iInter_closure_subset_closure_iInter_intrinsicInterior C hC hri).trans
    (closure_mono (iInter_mono fun _ ↦ intrinsicInterior_subset))

/-- Intrinsic interior commutes with finite intersections of convex sets sharing a point
in all their intrinsic interiors in a finite-dimensional real normed space. -/
theorem intrinsicInterior_iInter_eq_iInter_intrinsicInterior_of_finite [FiniteDimensional ℝ E]
    [Finite ι] (C : ι → Set E) (hC : ∀ i, Convex ℝ (C i))
    (hri : (⋂ i, intrinsicInterior ℝ (C i)).Nonempty) :
    intrinsicInterior ℝ (⋂ i, C i) = ⋂ i, intrinsicInterior ℝ (C i) := by
  have hsub : (⋂ i, intrinsicInterior ℝ (C i)) ⊆ ⋂ i, C i :=
    iInter_mono fun _ ↦ intrinsicInterior_subset
  have hc : Convex ℝ (⋂ i, C i) := convex_iInter hC
  have hci : Convex ℝ (⋂ i, intrinsicInterior ℝ (C i)) :=
    convex_iInter fun i ↦ (hC i).intrinsicInterior
  have hcl : closure (⋂ i, C i) = closure (⋂ i, intrinsicInterior ℝ (C i)) := by
    refine subset_antisymm ?_ (closure_mono hsub)
    rw [closure_iInter_eq_iInter_closure_of_common_intrinsicInterior C hC hri]
    exact iInter_closure_subset_closure_iInter_intrinsicInterior C hC hri
  refine subset_antisymm ?_ ?_
  · rw [← hc.intrinsicInterior_closure, hcl, hci.intrinsicInterior_closure]
    exact intrinsicInterior_subset
  · intro y hy
    exact (hc.mem_intrinsicInterior_iff_forall_exists_lineMap_mem (hri.mono hsub)).2
      (fun x hx ↦ exists_lineMap_mem_iInter_of_mem_intrinsicInterior C hC hx hy)

end IntrinsicInterior

/-- A continuous linear equivalence carries the intrinsic interior of a set onto the intrinsic
interior of its image. -/
public theorem ContinuousLinearEquiv.image_intrinsicInterior {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (e : E ≃L[𝕜] F) (s : Set E) :
    intrinsicInterior 𝕜 (e '' s) = e '' intrinsicInterior 𝕜 s :=
  e.toContinuousAffineEquiv.intrinsicInterior_image s

/-- The intrinsic interior of a set in a topological affine torsor is the intersection of an
ambient open set with the affine span of the set. -/
public theorem exists_isOpen_intrinsicInterior_eq_inter_affineSpan
    (𝕜 : Type*) {V P : Type*} [Ring 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [TopologicalSpace P] [AddTorsor V P] (s : Set P) :
    ∃ U : Set P, IsOpen U ∧ intrinsicInterior 𝕜 s = U ∩ (affineSpan 𝕜 s : Set P) := by
  let A := affineSpan 𝕜 s
  let f : A → P := Subtype.val
  have hopen : IsOpen[(‹TopologicalSpace P›).induced f] (interior (f ⁻¹' s)) :=
    isOpen_interior
  obtain ⟨U, hU, hpre⟩ := isOpen_induced_iff.mp hopen
  refine ⟨U, hU, ?_⟩
  have hrange : Set.range f = (A : Set P) := Subtype.range_coe
  change f '' interior (f ⁻¹' s) = U ∩ (A : Set P)
  rw [← hpre, Set.image_preimage_eq_inter_range, hrange]

/-- Intrinsic-interior membership pulls back along a continuous linear equivalence. -/
public theorem mem_intrinsicInterior_preimage_of_continuousLinearEquiv
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (e : V ≃L[ℝ] W) {s : Set W} {x : V}
    (hx : e x ∈ intrinsicInterior ℝ s) :
    x ∈ intrinsicInterior ℝ (e ⁻¹' s) := by
  rw [← e.image_symm_eq_preimage, e.symm.image_intrinsicInterior]
  exact ⟨e x, hx, e.symm_apply_apply x⟩

/-- Coordinatewise intrinsic-interior membership implies membership in the intrinsic interior
of the finite Cartesian product, including the empty product. -/
public theorem mem_intrinsicInterior_univ_pi_of_forall
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {p : ℕ}
    {s : Fin p → Set E} {v : Fin p → E}
    (hv : ∀ i : Fin p, v i ∈ intrinsicInterior ℝ (s i)) :
    v ∈ intrinsicInterior ℝ (Set.pi Set.univ s) := by
  classical
  induction p with
  | zero =>
      have hpi : Set.pi Set.univ s = (Set.univ : Set (Fin 0 → E)) := by
        ext w
        constructor
        · intro _
          trivial
        · intro _
          rw [Set.mem_pi]
          intro i _
          exact Fin.elim0 i
      -- In the zero-block case, the product set is the whole singleton function space.
      simp [hpi]
  | succ p ih =>
      let e : (Fin (p + 1) → E) ≃L[ℝ] E × (Fin p → E) :=
        (Fin.consLinearEquiv ℝ (fun _ : Fin (p + 1) ↦ E)).symm.toContinuousLinearEquiv
      have hhead : v 0 ∈ intrinsicInterior ℝ (s 0) := hv 0
      have htail :
          (fun i : Fin p ↦ v i.succ) ∈
            intrinsicInterior ℝ (Set.pi Set.univ (fun i : Fin p ↦ s i.succ)) :=
        ih (fun i ↦ hv i.succ)
      have hprod :
          e v ∈
            intrinsicInterior ℝ
              (s 0 ×ˢ Set.pi Set.univ (fun i : Fin p ↦ s i.succ)) := by
        -- Split the finite product into its head coordinate and tail block family.
        rw [intrinsicInterior_prod_eq]
        exact ⟨hhead, htail⟩
      have hpre :
          v ∈ intrinsicInterior ℝ (e ⁻¹' (s 0 ×ˢ Set.pi Set.univ (fun i : Fin p ↦ s i.succ))) :=
        mem_intrinsicInterior_preimage_of_continuousLinearEquiv e hprod
      have hset :
          e ⁻¹' (s 0 ×ˢ Set.pi Set.univ (fun i : Fin p ↦ s i.succ)) = Set.pi Set.univ s := by
        ext w
        constructor
        · intro hw
          have hw' : w 0 ∈ s 0 ∧ ∀ i : Fin p, w i.succ ∈ s i.succ := by
            simpa [e, Fin.tail] using hw
          rw [Set.mem_pi]
          intro i _
          refine Fin.cases ?_ ?_ i
          · simpa using hw'.1
          · intro j
            simpa using hw'.2 j
        · intro hw
          rw [Set.mem_pi] at hw
          have hhead' : w 0 ∈ s 0 := hw 0 (by simp)
          have htail' : ∀ i : Fin p, w i.succ ∈ s i.succ := fun i ↦ hw i.succ (by simp)
          simpa [e, Fin.tail] using And.intro hhead' htail'
      -- Rewrite the product-set pullback back to the original finite product owner.
      rwa [hset] at hpre

/-- If `a ∉ C`, then `{a}` and `C` have disjoint intrinsic interiors. -/
public lemma disjoint_intrinsicInterior_singleton_of_notMem {n : Nat} {a : Fin n → Real}
    {C : Set (Fin n → Real)} (ha : a ∉ C) :
    Disjoint (intrinsicInterior Real ({a} : Set (Fin n → Real))) (intrinsicInterior Real C) := by
  classical
  refine Set.disjoint_left.2 ?_
  intro x hx_single hxC
  have hx_eq : x = a := by
    simpa [intrinsicInterior_singleton] using hx_single
  have hx_memC : x ∈ C := (intrinsicInterior_subset (𝕜 := Real) (s := C)) hxC
  exact ha (by simpa [hx_eq] using hx_memC)

/-- For a nonempty convex subset `D` of a convex set `C`, the relative interior of `D`
is disjoint from the relative interior of `C` if and only if `D` itself is disjoint from
the relative interior of `C`. -/
public lemma disjoint_intrinsicInterior_left_iff_disjoint_of_subset {n : Nat} {C D : Set (Fin n → Real)}
    (hCconv : Convex Real C) (hDne : D.Nonempty) (hDconv : Convex Real D) (hDC : D ⊆ C) :
    Disjoint (intrinsicInterior ℝ D) (intrinsicInterior ℝ C) ↔ Disjoint D (intrinsicInterior ℝ C) := by
  constructor
  · intro hdisj
    refine Set.disjoint_left.2 ?_
    intro x hxD hxC
    obtain ⟨y, hyD⟩ := Set.Nonempty.intrinsicInterior hDconv hDne
    have hyC : y ∈ C := hDC (intrinsicInterior_subset hyD)
    have ht_pos : (0 : ℝ) < 1 / 2 := by norm_num
    have ht_le_one : (1 : ℝ) / 2 ≤ 1 := by norm_num
    have hDmid := hDconv.combo_intrinsicInterior_closure_mem_intrinsicInterior
      hyD (subset_closure hxD) ht_pos ht_le_one
    have hCmid := hCconv.combo_intrinsicInterior_closure_mem_intrinsicInterior
      hxC (subset_closure hyC) ht_pos ht_le_one
    have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hhalf] at hDmid hCmid
    rw [add_comm] at hCmid
    exact Set.disjoint_left.1 hdisj hDmid hCmid
  · intro hdisj
    exact Set.disjoint_left.2 fun _ hxD hxC =>
      Set.disjoint_left.1 hdisj (intrinsicInterior_subset hxD) hxC

/-- The intrinsic interior of a set with full affine span equals its ambient interior. -/
lemma intrinsicInterior_eq_interior_of_affineSpan_eq_top (𝕜 : Type*) {V P : Type*}
    [Ring 𝕜] [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace P] [AddTorsor V P]
    (C : Set P) (hspan : affineSpan 𝕜 C = ⊤) :
    intrinsicInterior 𝕜 C = interior C := by
  classical
  -- Reduce the affine span to `⊤`, so the intrinsic interior is taken in the subtype `Set.univ`.
  have h₁ :
      intrinsicInterior 𝕜 C =
        ((↑) : (↥(Set.univ : Set P) → P)) ''
          interior (((↑) : (↥(Set.univ : Set P) → P)) ⁻¹' C) := by
    rw [intrinsicInterior]
    rw [hspan]
    rfl
  -- Transport `interior` along the homeomorphism `(Set.univ : Set X) ≃ₜ X`.
  let e : (Set.univ : Set P) ≃ₜ P :=
    Homeomorph.Set.univ P
  have hpre :
      interior (e ⁻¹' C) = e ⁻¹' interior C := by
    simpa using (e.preimage_interior C).symm
  -- Finish by rewriting everything in terms of `e` and using `Equiv.image_preimage`.
  have h₂ :
      ((↑) : (↥(Set.univ : Set P) → P)) ''
          interior (((↑) : (↥(Set.univ : Set P) → P)) ⁻¹' C) =
        interior C := by
    -- `e.toEquiv` is `Equiv.Set.univ`, whose `toFun` is `Subtype.val`.
    calc
      ((↑) : (↥(Set.univ : Set P) → P)) ''
          interior (((↑) : (↥(Set.univ : Set P) → P)) ⁻¹' C)
          =
          e '' interior (e ⁻¹' C) := by
            rfl
      _ = e '' (e ⁻¹' interior C) := by simp [hpre]
      _ = interior C := by
            simp
  simpa [h₁] using h₂

/-- A maximizer of a continuous real linear functional is outside the intrinsic interior
of a set on which the functional takes a strictly smaller value. -/
lemma IsMaxOn.not_mem_intrinsicInterior_of_exists_lt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} {x : E} {l : StrongDual ℝ E}
    (hexists : ∃ y, y ∈ C ∧ l y < l x) (hxmax : IsMaxOn (fun y => l y) C x) :
    x ∉ intrinsicInterior ℝ C := by
  intro hx
  obtain ⟨y, hy, hylt⟩ := hexists
  obtain ⟨t, ht, hz⟩ := exists_lineMap_mem_of_mem_intrinsicInterior hx hy
  have hle := isMaxOn_iff.mp hxmax _ hz
  rw [AffineMap.lineMap_apply_module', map_add, map_smul, map_sub, smul_eq_mul] at hle
  have hpos := mul_pos (sub_pos.mpr ht) (sub_pos.mpr hylt)
  linarith
