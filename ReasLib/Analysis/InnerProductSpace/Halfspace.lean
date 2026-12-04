/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang, Chenyi Li, Yifan Bai, Zaiwen Wen, Yuhao Jiang
-/

module

public import ReasLib.Analysis.Convex.Cone
public import ReasLib.LinearAlgebra.Matrix.Dual
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import ReasLib.Analysis.InnerProductSpace.Orthogonal

/-!
# Half-spaces in real inner product spaces

The closed half-space determined by a normal vector and an offset, expressed as the
sublevel set of the associated inner-product functional.
-/

universe u

open scoped RealInnerProductSpace

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The closed half-space with normal vector `a` and offset `b`, the set of points `x`
such that `⟪a, x⟫ ≤ b`. -/
public noncomputable def halfSpace (a : E) (b : ℝ) : Set E :=
  (innerSL ℝ a) ⁻¹' Set.Iic b

/-- A point lies in the closed half-space `halfSpace a b` exactly when its inner product
with the normal vector `a` is at most the offset `b`. -/
public theorem mem_halfSpace_iff {a x : E} {b : ℝ} :
    x ∈ halfSpace a b ↔ ⟪a, x⟫ ≤ b := by
  simp [halfSpace]

/-- The closed half-space with normal `u` and offset `η` is the closed sublevel set
of the real inner-product functional `x ↦ ⟪x, u⟫_ℝ` at `η`. -/
public theorem halfSpace_eq_preimage_innerSLFlip (u : E) (η : ℝ) :
    halfSpace u η = (innerSLFlip ℝ u) ⁻¹' Set.Iic η := by
  ext x
  change (innerSL ℝ u) x ≤ η ↔ (innerSLFlip ℝ u) x ≤ η
  rw [innerSL_apply_apply, innerSLFlip_apply_apply, real_inner_comm x u]

/-- A point `x` lies in the closed half-space with normal `u` and offset `η`
exactly when `⟪x, u⟫_ℝ ≤ η`. -/
public theorem mem_halfSpace_iff_inner_right {u x : E} {η : ℝ} :
    x ∈ halfSpace u η ↔ ⟪x, u⟫ ≤ η := by
  rw [mem_halfSpace_iff, real_inner_comm x u]

@[expose] public section

/-- The open half-space with normal `u` and offset `η` is the strict sublevel set
of the real inner-product functional `x ↦ ⟪x, u⟫_ℝ` at `η`. -/
noncomputable def openHalfSpace (u : E) (η : ℝ) : Set E :=
  (innerSLFlip ℝ u) ⁻¹' Set.Iio η

/-- A point `x` lies in the open half-space with normal `u` and offset `η`
exactly when `⟪x, u⟫_ℝ < η`. -/
theorem mem_openHalfSpace_iff {u x : E} {η : ℝ} :
    x ∈ openHalfSpace u η ↔ ⟪x, u⟫ < η := by
  rw [openHalfSpace]
  change (innerSLFlip ℝ u) x < η ↔ _
  rw [innerSLFlip_apply_apply]

end

/-- The inner-product sublevel half-space is convex: its defining inequality is preserved
under convex combinations. -/
public lemma convex_halfSpace_owner (a : E) (α : ℝ) : Convex ℝ (halfSpace a α) := by
  intro x hx y hy t₁ t₂ ht₁ ht₂ hsum
  rw [mem_halfSpace_iff] at hx hy ⊢
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  calc
    t₁ * inner ℝ a x + t₂ * inner ℝ a y ≤ t₁ * α + t₂ * α := by
      gcongr
    _ = (t₁ + t₂) * α := by
      ring
    _ = α := by
      rw [hsum, one_mul]

section

open scoped Pointwise

/-- The zero-offset half-space is a cone under positive dilations: it equals the set
of its positive real multiples. -/
public theorem halfSpace_zero_eq_pos_smul (u : E) :
    halfSpace u 0 = (Set.Ioi (0 : ℝ) : Set ℝ) • halfSpace u 0 := by
  ext x
  constructor
  · intro hx
    -- Each point is a positive multiple of itself with scalar `1`.
    exact Set.mem_smul.mpr ⟨1, by simp, x, hx, by simp⟩
  · intro hx
    rcases Set.mem_smul.mp hx with ⟨a, ha, y, hy, rfl⟩
    rw [mem_halfSpace_iff] at hy ⊢
    rw [real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos (Set.mem_Ioi.mp ha).le hy

/-- For a nonzero normal `u`, the open ball centered at `-u` with radius `‖u‖` is
contained in the zero-offset half-space with normal `u`. -/
public theorem ball_neg_subset_halfSpace_zero {u : E} (hu : u ≠ 0) :
    Metric.ball (-u) ‖u‖ ⊆ halfSpace u 0 := by
  intro x hx
  rw [mem_halfSpace_iff]
  have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hxu_norm : ‖x + u‖ < ‖u‖ := by
    simpa only [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] using hx
  have hmul_lt : ‖u‖ * ‖x + u‖ < ‖u‖ ^ 2 := by
    simpa only [pow_two] using mul_lt_mul_of_pos_left hxu_norm hu_norm_pos
  have hinner_lt : ⟪u, x + u⟫ < ‖u‖ ^ 2 :=
    (real_inner_le_norm u (x + u)).trans_lt hmul_lt
  rw [inner_add_right, real_inner_self_eq_norm_sq] at hinner_lt
  linarith

/-- Vectors orthogonal to the line spanned by `u` lie in both the zero-offset
half-space with normal `u` and its pointwise negative. -/
public theorem orthogonal_span_singleton_subset_halfSpace_zero_inter_neg (u : E) :
    ((ℝ ∙ u)ᗮ : Set E) ⊆ halfSpace u 0 ∩ -halfSpace u 0 := by
  intro x hx
  have hx_orth : ⟪u, x⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hx
  constructor
  · exact mem_halfSpace_iff.mpr (le_of_eq hx_orth)
  · rw [Set.mem_neg, mem_halfSpace_iff]
    simp [inner_neg_right, hx_orth]

/-- The zero-offset half-space with normal `u` is solid, meaning that its interior
is nonempty. -/
public theorem interior_halfSpace_zero_nonempty (u : E) :
    (interior (halfSpace u 0)).Nonempty := by
  by_cases hu : u = 0
  · -- The half-space with zero normal is the entire space.
    have hzero : halfSpace u 0 = Set.univ := by
      ext x
      simp [mem_halfSpace_iff, hu]
    simp [hzero]
  · refine ⟨-u, ?_⟩
    rw [mem_interior_iff_mem_nhds]
    exact Filter.mem_of_superset (Metric.ball_mem_nhds _ (norm_pos_iff.mpr hu))
      (ball_neg_subset_halfSpace_zero hu)

/-- In a real inner product space of rank greater than one, the zero-offset
half-space with normal `u` is not pointed: its intersection with its pointwise
negative contains a vector other than zero. -/
public theorem halfSpace_zero_inter_neg_ne_singleton_of_one_lt_rank (u : E)
    (h_dim : 1 < Module.rank ℝ E) :
    ¬ (halfSpace u 0 ∩ -halfSpace u 0 = ({0} : Set E)) := by
  intro hEq
  by_cases hu : u = 0
  · have h_rank_pos : 0 < Module.rank ℝ E := lt_trans (by simp) h_dim
    obtain ⟨x, hx_ne⟩ : ∃ x : E, x ≠ 0 := rank_pos_iff_exists_ne_zero.mp h_rank_pos
    have hx_mem : x ∈ halfSpace u 0 ∩ -halfSpace u 0 := by
      simp [halfSpace, hu]
    rw [hEq] at hx_mem
    exact hx_ne (Set.mem_singleton_iff.mp hx_mem)
  · obtain ⟨x, hx_ne, hx_orth⟩ :=
      Submodule.exists_ne_zero_mem_orthogonal_span_singleton_of_one_lt_rank hu h_dim
    have hx_mem := orthogonal_span_singleton_subset_halfSpace_zero_inter_neg u hx_orth
    rw [hEq] at hx_mem
    exact hx_ne (Set.mem_singleton_iff.mp hx_mem)

end

@[expose] public section

open WithLp

variable {ι : Type*} [Fintype ι]

/-- The pullback of a closed half-space to the coordinate space `ι → ℝ` along the
canonical `L²` equivalence `WithLp.toLp 2`. -/
noncomputable def coordinateHalfSpace (a : ι → ℝ) (b : ℝ) : Set (ι → ℝ) :=
  (toLp 2) ⁻¹' halfSpace (toLp 2 a) b

-- Proof sketch: membership in the pulled-back half-space means
-- `⟪toLp 2 a, toLp 2 x⟫ ≤ b`; the standard `toLp` inner-product bridge rewrites this as the
-- coordinate inequality `dotProduct a x ≤ b`.
/-- A coordinate vector `x` lies in `coordinateHalfSpace a b` exactly when
`dotProduct a x ≤ b`. -/
@[simp] theorem mem_coordinateHalfSpace_iff (a x : ι → ℝ) (b : ℝ) :
    x ∈ coordinateHalfSpace a b ↔ dotProduct a x ≤ b := by
  rw [coordinateHalfSpace, Set.mem_preimage, mem_halfSpace_iff]
  rw [show inner ℝ (toLp 2 a) (toLp 2 x) = dotProduct a x by
    simpa [dotProduct_comm] using (EuclideanSpace.inner_toLp_toLp a x)]


end

public section

/-- A dot-product sublevel set is convex for every normal and offset. -/
lemma convex_dotProduct_le (n : Nat) (b : Fin n → Real) (β : Real) :
    Convex Real {x : Fin n → Real | x ⬝ᵥ b ≤ β} := by
  simpa using
    (convex_halfSpace_le (f:=fun x : Fin n → Real => x ⬝ᵥ b)
      (h:=isLinearMap_dotProduct_left n b) β)

/-- For vectors `b i ∈ Real^n` and scalars `β i ∈ Real` indexed by an
arbitrary set `ι`, the set `C = {x | ⟪x, b i⟫ ≤ β i, ∀ i}` is convex. -/
theorem convex_set_of_dotProduct_le {ι : Sort*} (n : Nat) (b : ι → Fin n → Real)
    (β : ι → Real) :
    Convex Real {x : Fin n → Real | ∀ i, x ⬝ᵥ b i ≤ β i} := by
  have hC : ∀ i, Convex Real {x : Fin n → Real | x ⬝ᵥ b i ≤ β i} := fun i =>
    convex_dotProduct_le n (b i) (β i)
  have hset :
      (⋂ i, {x : Fin n → Real | x ⬝ᵥ b i ≤ β i}) =
        {x : Fin n → Real | ∀ i, x ⬝ᵥ b i ≤ β i} := by
    ext x
    simp
  simpa [hset] using (convex_iInter (s := fun i => {x : Fin n → Real | x ⬝ᵥ b i ≤ β i}) hC)

/-- A homogeneous dot-product sublevel set is closed under positive scaling. -/
lemma IsConeSet_dotProduct_le_zero (n : Nat) (b : Fin n → Real) :
    IsConeSet n {x : Fin n → Real | x ⬝ᵥ b ≤ 0} := by
  intro x hx t ht
  have hsmul : t • (x ⬝ᵥ b) ≤ 0 :=
    smul_nonpos_of_nonneg_of_nonpos (le_of_lt ht) hx
  simpa only [Set.mem_ofPred_eq, smul_dotProduct] using hsmul

/-- A homogeneous dot-product sublevel set is a convex cone. -/
lemma IsConvexCone_dotProduct_le_zero (n : Nat) (b : Fin n → Real) :
    IsConvexCone n {x : Fin n → Real | x ⬝ᵥ b ≤ 0} := by
  refine ⟨IsConeSet_dotProduct_le_zero n b, ?_⟩
  simpa using (convex_dotProduct_le n b (0 : Real))

/-- Intersections of dot-product half-spaces encode pointwise inequalities. -/
private lemma iInter_setOf_dotProduct_le_zero {ι : Sort*} (n : Nat) (b : ι → Fin n → Real) :
    (⋂ i, {x : Fin n → Real | x ⬝ᵥ b i ≤ 0}) =
      {x : Fin n → Real | ∀ i, x ⬝ᵥ b i ≤ 0} := by
  ext x
  simp

/-- Let `b i ∈ Real^n` for `i ∈ I`, where `I` is an arbitrary index set.
Then `K = {x ∈ Real^n | ⟪x, b i⟫ ≤ 0, i ∈ I}` is a convex cone. -/
theorem convexCone_of_dotProduct_le_zero {ι : Sort*} (n : Nat) (b : ι → Fin n → Real) :
    IsConvexCone n {x : Fin n → Real | ∀ i, x ⬝ᵥ b i ≤ 0} := by
  have hK :
      ∀ i, IsConvexCone n {x : Fin n → Real | x ⬝ᵥ b i ≤ 0} := fun i =>
    IsConvexCone_dotProduct_le_zero n (b i)
  simpa [iInter_setOf_dotProduct_le_zero (n:=n) (b:=b)] using
    (convexCone_iInter_family (n:=n)
      (K:=fun i => {x : Fin n → Real | x ⬝ᵥ b i ≤ 0}) hK)

/-- The `≥` dot-product half-space is convex. -/
lemma convex_dotProduct_ge (n : Nat) (b : Fin n → Real) (β : Real) :
    Convex Real ({x : Fin n → Real | β ≤ x ⬝ᵥ b}) := by
  exact convex_halfSpace_ge (isLinearMap_dotProduct_left n b) β

/-- The strict dot-product half-spaces (`<` and `>`) are convex. -/
lemma convex_dotProduct_lt_and_gt (n : Nat) (b : Fin n → Real) (β : Real) :
    Convex Real ({x : Fin n → Real | x ⬝ᵥ b < β}) ∧ Convex Real ({x : Fin n → Real | β < x ⬝ᵥ b}) := by
  exact ⟨convex_halfSpace_lt (isLinearMap_dotProduct_left n b) β,
    convex_halfSpace_gt (isLinearMap_dotProduct_left n b) β⟩

/-- For non-zero `b ∈ Real^n` and `β ∈ Real`, each of the four half-spaces
`{x | ⟪x, b⟫ ≤ β}`, `{x | ⟪x, b⟫ ≥ β}`, `{x | ⟪x, b⟫ < β}`, `{x | ⟪x, b⟫ > β}` is a convex
subset of `Real^n`. -/
theorem convex_dotProduct_halfspaces (n : Nat) (b : Fin n → Real) (_hb : b ≠ 0) (β : Real) :
    Convex Real ({x : Fin n → Real | x ⬝ᵥ b ≤ β}) ∧
      Convex Real ({x : Fin n → Real | β ≤ x ⬝ᵥ b}) ∧
      Convex Real ({x : Fin n → Real | x ⬝ᵥ b < β}) ∧
      Convex Real ({x : Fin n → Real | β < x ⬝ᵥ b}) := by
  exact ⟨convex_dotProduct_le n b β, convex_dotProduct_ge n b β, convex_dotProduct_lt_and_gt n b β⟩

/-- Dot products with `b` after shifting by `± b` in the left argument. -/
private lemma dotProduct_shift_by_b (n : Nat) (b x : Fin n → Real) :
    (x + b) ⬝ᵥ b = x ⬝ᵥ b + b ⬝ᵥ b ∧ (x - b) ⬝ᵥ b = x ⬝ᵥ b - b ⬝ᵥ b := by
  exact ⟨add_dotProduct x b b, sub_dotProduct x b b⟩

/-- For any non-zero `b ∈ Real^n` and any `β ∈ Real`, each of the four
half-spaces `{x | ⟪x, b⟫ ≤ β}`, `{x | ⟪x, b⟫ ≥ β}`, `{x | ⟪x, b⟫ < β}`, `{x | ⟪x, b⟫ > β}`
is non-empty. -/
theorem dotProduct_halfspaces_nonempty (n : Nat) (b : Fin n → Real) (hb : b ≠ 0) (β : Real) :
    ({x : Fin n → Real | x ⬝ᵥ b ≤ β}).Nonempty ∧
      ({x : Fin n → Real | β ≤ x ⬝ᵥ b}).Nonempty ∧
      ({x : Fin n → Real | x ⬝ᵥ b < β}).Nonempty ∧
      ({x : Fin n → Real | β < x ⬝ᵥ b}).Nonempty := by
  have hbpos : 0 < b ⬝ᵥ b := dotProduct_self_pos_of_ne_zero (b := b) hb
  obtain ⟨x0, hx0⟩ := exists_dotProduct_eq_of_ne_zero n b β hb
  refine ⟨?_, ?_⟩
  · refine ⟨x0, ?_⟩
    simp [hx0]
  refine ⟨?_, ?_⟩
  · refine ⟨x0, ?_⟩
    simp [hx0]
  refine ⟨?_, ?_⟩
  · refine ⟨x0 - b, ?_⟩
    have hminus : (x0 - b) ⬝ᵥ b = x0 ⬝ᵥ b - b ⬝ᵥ b :=
      (dotProduct_shift_by_b n b x0).2
    have : β - b ⬝ᵥ b < β := sub_lt_self β hbpos
    simpa [hminus, hx0] using this
  · refine ⟨x0 + b, ?_⟩
    have hplus : (x0 + b) ⬝ᵥ b = x0 ⬝ᵥ b + b ⬝ᵥ b :=
      (dotProduct_shift_by_b n b x0).1
    have : β < β + b ⬝ᵥ b := lt_add_of_pos_right β hbpos
    simpa [hplus, hx0] using this

/-- A comparison symbol for linear inequalities/equations. -/
inductive LinearComparison : Type
  | le
  | ge
  | lt
  | gt
  | eq

/-- Interpret `⟪x, b⟫ (rel) β` as a subset of `Real^n`. -/
@[expose] def linearComparisonSet (n : Nat) (b : Fin n → Real) (β : Real) :
    LinearComparison → Set (Fin n → Real)
  | .le => {x : Fin n → Real | x ⬝ᵥ b ≤ β}
  | .ge => {x : Fin n → Real | β ≤ x ⬝ᵥ b}
  | .lt => {x : Fin n → Real | x ⬝ᵥ b < β}
  | .gt => {x : Fin n → Real | β < x ⬝ᵥ b}
  | .eq => {x : Fin n → Real | x ⬝ᵥ b = β}

/-- The hyperplane `{x | ⟪x, b⟫ = β}` is convex, as an intersection of the two closed half-spaces
`{x | ⟪x, b⟫ ≤ β}` and `{x | ⟪x, b⟫ ≥ β}`. -/
lemma convex_dotProduct_eq (n : Nat) (b : Fin n → Real) (β : Real) :
    Convex Real {x : Fin n → Real | x ⬝ᵥ b = β} := by
  exact convex_hyperplane (isLinearMap_dotProduct_left n b) β

/-- Each of the five comparison relations (`≤`, `≥`, `<`, `>`, `=`) defines a convex subset of
`Real^n` via `linearComparisonSet`. -/
lemma convex_linearComparisonSet (n : Nat) (b : Fin n → Real) (β : Real) (r : LinearComparison) :
    Convex Real (linearComparisonSet n b β r) := by
  cases r with
  | le =>
      simpa [linearComparisonSet] using (convex_dotProduct_le n b β)
  | ge =>
      simpa [linearComparisonSet] using (convex_dotProduct_ge n b β)
  | lt =>
      simpa [linearComparisonSet] using (convex_dotProduct_lt_and_gt n b β).1
  | gt =>
      simpa [linearComparisonSet] using (convex_dotProduct_lt_and_gt n b β).2
  | eq =>
      simpa [linearComparisonSet] using (convex_dotProduct_eq n b β)

/-- The solution set of a family of linear comparisons is the intersection of the individual
constraint sets. -/
lemma solutionSet_linearComparison_eq_iInter {ι : Sort*} (n : Nat) (b : ι → Fin n → Real)
    (β : ι → Real) (rel : ι → LinearComparison) :
    {x : Fin n → Real | ∀ i, x ∈ linearComparisonSet n (b i) (β i) (rel i)} =
      ⋂ i, linearComparisonSet n (b i) (β i) (rel i) := by
  ext x
  simp

/-- Given any system of simultaneous linear inequalities and equations in `n`
variables, obtained by combining relations of the form `⟪x, b i⟫ ≤ β i`, `⟪x, b i⟫ ≥ β i`,
`⟪x, b i⟫ < β i`, `⟪x, b i⟫ > β i`, and `⟪x, b i⟫ = β i` (with `b i ∈ Real^n` and
`β i ∈ Real`), the set of all solutions `C ⊆ Real^n` is convex. -/
theorem convex_solutionSet_linearComparison {ι : Sort*} (n : Nat) (b : ι → Fin n → Real)
    (β : ι → Real) (rel : ι → LinearComparison) :
    Convex Real {x : Fin n → Real | ∀ i, x ∈ linearComparisonSet n (b i) (β i) (rel i)} := by
  have hC : ∀ i, Convex Real (linearComparisonSet n (b i) (β i) (rel i)) := fun i =>
    convex_linearComparisonSet n (b i) (β i) (rel i)
  simpa [solutionSet_linearComparison_eq_iInter (n := n) (b := b) (β := β) (rel := rel)] using
    (convex_iInter hC)

/-- Rewrite `∀ i, 0 ≤ ⟪x, b i⟫` as `∀ i, ⟪x, -b i⟫ ≤ 0`. -/
private lemma setOf_forall_dotProduct_ge_zero_eq_setOf_forall_dotProduct_le_zero_neg {ι : Sort*}
    (n : Nat) (b : ι → Fin n → Real) :
    {x : Fin n → Real | ∀ i, 0 ≤ x ⬝ᵥ b i} =
      {x : Fin n → Real | ∀ i, x ⬝ᵥ (-b i) ≤ 0} := by
  ext x
  constructor
  · intro hx i
    have : -(x ⬝ᵥ b i) ≤ (0 : Real) := (neg_nonpos).2 (hx i)
    simpa [dotProduct_neg] using this
  · intro hx i
    have : -(x ⬝ᵥ b i) ≤ (0 : Real) := by
      simpa [dotProduct_neg] using hx i
    exact (neg_nonpos).1 this

/-- Let `b i ∈ Real^n` for `i ∈ I`, where `I` is an arbitrary index set.
Then `K = {x ∈ Real^n | ⟪x, b i⟫ ≥ 0, i ∈ I}` is a convex cone. -/
theorem convexCone_of_dotProduct_ge_zero {ι : Sort*} (n : Nat) (b : ι → Fin n → Real) :
    IsConvexCone n {x : Fin n → Real | ∀ i, 0 ≤ x ⬝ᵥ b i} := by
  simpa [setOf_forall_dotProduct_ge_zero_eq_setOf_forall_dotProduct_le_zero_neg (n := n) (b := b)]
    using (convexCone_of_dotProduct_le_zero (n := n) (b := fun i => -b i))

/-- Pointwise add-closure for `{x | ∀ i, 0 < x ⬝ᵥ b i}`. -/
private lemma add_mem_setOf_forall_dotProduct_pos {ι : Sort*} {n : Nat} {b : ι → Fin n → Real}
    {x y : Fin n → Real} :
    (∀ i, 0 < x ⬝ᵥ b i) → (∀ i, 0 < y ⬝ᵥ b i) → (∀ i, 0 < (x + y) ⬝ᵥ b i) := by
  intro hx hy i
  have hpos : 0 < x ⬝ᵥ b i + y ⬝ᵥ b i := add_pos (hx i) (hy i)
  simpa [add_dotProduct] using hpos

/-- Pointwise positive-scalar closure for `{x | ∀ i, 0 < x ⬝ᵥ b i}`. -/
private lemma smul_mem_setOf_forall_dotProduct_pos {ι : Sort*} {n : Nat} {b : ι → Fin n → Real}
    {x : Fin n → Real} {t : Real} :
    (∀ i, 0 < x ⬝ᵥ b i) → 0 < t → (∀ i, 0 < (t • x) ⬝ᵥ b i) := by
  intro hx ht i
  have hpos : 0 < t * (x ⬝ᵥ b i) := mul_pos ht (hx i)
  simpa [smul_dotProduct] using hpos

/-- Let `b i ∈ Real^n` for `i ∈ I`, where `I` is an arbitrary index set.
Then `K = {x ∈ Real^n | ⟪x, b i⟫ > 0, i ∈ I}` is a convex cone. -/
theorem convexCone_of_dotProduct_pos {ι : Sort*} (n : Nat) (b : ι → Fin n → Real) :
    IsConvexCone n {x : Fin n → Real | ∀ i, 0 < x ⬝ᵥ b i} := by
  refine (isConvexCone_iff_add_closed_and_pos_smul_closed n
    {x : Fin n → Real | ∀ i, 0 < x ⬝ᵥ b i}).2 ?_
  refine ⟨?_, ?_⟩
  · intro x hx y hy
    exact add_mem_setOf_forall_dotProduct_pos (x := x) (y := y) hx hy
  · intro x hx t ht
    exact smul_mem_setOf_forall_dotProduct_pos (x := x) (t := t) hx ht

/-- Rewrite `∀ i, ⟪x, b i⟫ < 0` as `∀ i, 0 < ⟪x, -b i⟫`. -/
private lemma setOf_forall_dotProduct_lt_zero_eq_setOf_forall_dotProduct_pos_neg {ι : Sort*}
    (n : Nat) (b : ι → Fin n → Real) :
    {x : Fin n → Real | ∀ i, x ⬝ᵥ b i < 0} =
      {x : Fin n → Real | ∀ i, 0 < x ⬝ᵥ (-b i)} := by
  ext x
  constructor
  · intro hx i
    have : 0 < -(x ⬝ᵥ b i) := (neg_pos).2 (hx i)
    simpa [dotProduct_neg] using this
  · intro hx i
    have : 0 < -(x ⬝ᵥ b i) := by
      simpa [dotProduct_neg] using hx i
    exact (neg_pos).1 this

/-- Let `b i ∈ Real^n` for `i ∈ I`, where `I` is an arbitrary index set.
Then `K = {x ∈ Real^n | ⟪x, b i⟫ < 0, i ∈ I}` is a convex cone. -/
theorem convexCone_of_dotProduct_lt_zero {ι : Sort*} (n : Nat) (b : ι → Fin n → Real) :
    IsConvexCone n {x : Fin n → Real | ∀ i, x ⬝ᵥ b i < 0} := by
  simpa [setOf_forall_dotProduct_lt_zero_eq_setOf_forall_dotProduct_pos_neg (n := n) (b := b)]
    using (convexCone_of_dotProduct_pos (ι := ι) (n := n) (b := fun i => -b i))

/-- Pointwise add-closure for `{x | ∀ i, x ⬝ᵥ b i = 0}`. -/
private lemma add_mem_setOf_forall_dotProduct_eq_zero {ι : Sort*} {n : Nat} {b : ι → Fin n → Real}
    {x y : Fin n → Real} :
    (∀ i, x ⬝ᵥ b i = 0) → (∀ i, y ⬝ᵥ b i = 0) → (∀ i, (x + y) ⬝ᵥ b i = 0) := by
  intro hx hy i
  simp [add_dotProduct, hx i, hy i]

/-- Pointwise scalar closure for `{x | ∀ i, x ⬝ᵥ b i = 0}`. -/
private lemma smul_mem_setOf_forall_dotProduct_eq_zero {ι : Sort*} {n : Nat} {b : ι → Fin n → Real}
    {x : Fin n → Real} {t : Real} :
    (∀ i, x ⬝ᵥ b i = 0) → (∀ i, (t • x) ⬝ᵥ b i = 0) := by
  intro hx i
  simp [smul_dotProduct, hx i]

/-- Let `b i ∈ Real^n` for `i ∈ I`, where `I` is an arbitrary index set.
Then `K = {x ∈ Real^n | ⟪x, b i⟫ = 0, i ∈ I}` is a convex cone. -/
theorem convexCone_of_dotProduct_eq_zero {ι : Sort*} (n : Nat) (b : ι → Fin n → Real) :
    IsConvexCone n {x : Fin n → Real | ∀ i, x ⬝ᵥ b i = 0} := by
  refine (isConvexCone_iff_add_closed_and_pos_smul_closed n
    {x : Fin n → Real | ∀ i, x ⬝ᵥ b i = 0}).2 ?_
  refine ⟨?_, ?_⟩
  · intro x hx y hy
    exact add_mem_setOf_forall_dotProduct_eq_zero (x := x) (y := y) hx hy
  · intro x hx t ht
    exact smul_mem_setOf_forall_dotProduct_eq_zero (x := x) (t := t) hx

/-- Each homogeneous linear comparison set `⟪x, b⟫ (rel) 0` is a convex cone. -/
lemma convexCone_linearComparisonSet_zero (n : Nat) (b : Fin n → Real) (r : LinearComparison) :
    IsConvexCone n (linearComparisonSet n b (0 : Real) r) := by
  cases r with
  | le => exact IsConvexCone_dotProduct_le_zero n b
  | ge =>
      simpa only [linearComparisonSet, forall_const] using
        (convexCone_of_dotProduct_ge_zero n (fun _ : Unit => b))
  | lt =>
      simpa only [linearComparisonSet, forall_const] using
        (convexCone_of_dotProduct_lt_zero n (fun _ : Unit => b))
  | gt =>
      simpa only [linearComparisonSet, forall_const] using
        (convexCone_of_dotProduct_pos n (fun _ : Unit => b))
  | eq =>
      simpa only [linearComparisonSet, forall_const] using
        (convexCone_of_dotProduct_eq_zero n (fun _ : Unit => b))

/-- Let `b i ∈ Real^n` for `i ∈ I`, where `I` is an arbitrary index set, and
consider a system of homogeneous linear relations of the form `⟪x, b i⟫ ≤ 0`, `⟪x, b i⟫ ≥ 0`,
`⟪x, b i⟫ < 0`, `⟪x, b i⟫ > 0`, and `⟪x, b i⟫ = 0` for various indices `i ∈ I`. Then the set
`K` of all solutions `x ∈ Real^n` is a convex cone. -/
theorem convexCone_solutionSet_homogeneous_linearComparison {ι : Sort*} (n : Nat)
    (b : ι → Fin n → Real) (rel : ι → LinearComparison) :
    IsConvexCone n
      {x : Fin n → Real | ∀ i, x ∈ linearComparisonSet n (b i) (0 : Real) (rel i)} := by
  have hK : ∀ i, IsConvexCone n (linearComparisonSet n (b i) (0 : Real) (rel i)) := fun i =>
    convexCone_linearComparisonSet_zero n (b i) (rel i)
  simpa [solutionSet_linearComparison_eq_iInter (n := n) (b := b) (β := fun _ => (0 : Real))
    (rel := rel)] using
    (convexCone_iInter_family (n := n)
      (K := fun i => linearComparisonSet n (b i) (0 : Real) (rel i)) hK)

/-- The open and closed half-spaces corresponding to a hyperplane through
the origin are convex cones. Concretely, for `b : Real^n`, the hyperplane `{x | ⟪x, b⟫ = 0}`
has associated closed half-spaces `{x | ⟪x, b⟫ ≤ 0}`, `{x | ⟪x, b⟫ ≥ 0}` and open half-spaces
`{x | ⟪x, b⟫ < 0}`, `{x | ⟪x, b⟫ > 0}`. -/
theorem dotProduct_halfspaces_zero_isConvexCone (n : Nat) (b : Fin n → Real) :
    IsConvexCone n ({x : Fin n → Real | x ⬝ᵥ b ≤ 0}) ∧
      IsConvexCone n ({x : Fin n → Real | 0 ≤ x ⬝ᵥ b}) ∧
      IsConvexCone n ({x : Fin n → Real | x ⬝ᵥ b < 0}) ∧
      IsConvexCone n ({x : Fin n → Real | 0 < x ⬝ᵥ b}) := by
  exact ⟨convexCone_linearComparisonSet_zero n b .le,
    convexCone_linearComparisonSet_zero n b .ge,
    convexCone_linearComparisonSet_zero n b .lt,
    convexCone_linearComparisonSet_zero n b .gt⟩
