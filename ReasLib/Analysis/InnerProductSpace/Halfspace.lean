/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang, Chenyi Li, Yifan Bai, Zaiwen Wen, Yuhao Jiang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Cone
public import ReasLib.Geometry.Convex.Cone.Nonempty
public import ReasLib.LinearAlgebra.Matrix.Dual
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import ReasLib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Topology.Instances.Matrix

/-!
# Half-spaces in real inner product spaces

The closed half-space determined by a normal vector and an offset, expressed as the
sublevel set of the associated inner-product functional.
-/

universe u

open scoped RealInnerProductSpace

namespace Set

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The intersection of the closed homogeneous half-spaces `{x | ⟪x, b i⟫ ≤ 0}`
for the indexed family of normals `b`. -/
@[expose] public def innerNonposHalfspaceIntersection (b : ι → E) : Set E :=
  { x | ∀ i, ⟪x, b i⟫ ≤ (0 : ℝ) }

/-- Membership in the intersection means the inner product with each normal
`b i` is nonpositive. -/
public theorem mem_innerNonposHalfspaceIntersection_iff {b : ι → E} {x : E} :
    x ∈ innerNonposHalfspaceIntersection b ↔ ∀ i, ⟪x, b i⟫ ≤ (0 : ℝ) :=
  Iff.rfl

/-- The intersection of an indexed family of closed homogeneous half-spaces is a nonempty
convex cone containing zero. -/
public theorem isNonemptyConvexCone_innerNonposHalfspaceIntersection (b : ι → E) :
    IsNonemptyConvexCone ℝ (innerNonposHalfspaceIntersection b) := by
  refine isNonemptyConvexCone_iff.2 ⟨⟨⟨0, ?_⟩, ?_⟩, ?_⟩
  · intro i
    simp
  · intro a ha x hx i
    have hxi : ⟪x, b i⟫ ≤ (0 : ℝ) := hx i
    simpa [real_inner_smul_left] using
      mul_nonpos_of_nonneg_of_nonpos ha.le hxi
  · intro x y hx hy i
    simpa [inner_add_left] using add_nonpos (hx i) (hy i)

end Set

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

/-- Membership in the open lower half-space is the strict inequality `⟪u, x⟫ < η`. -/
@[simp] theorem mem_openHalfSpace_iff_inner_left {u x : E} {η : ℝ} :
    x ∈ openHalfSpace u η ↔ ⟪u, x⟫ < η := by
  rw [mem_openHalfSpace_iff, real_inner_comm x u]

namespace InnerProductSpace

/-- The closed upper half-space with normal `u` and offset `η` consists of the points `x`
with `η ≤ ⟪u, x⟫`. -/
noncomputable def upperHalfSpace (u : E) (η : ℝ) : Set E :=
  halfSpace (-u) (-η)

/-- Membership in the closed upper half-space is the inequality `η ≤ ⟪u, x⟫`. -/
@[simp] theorem mem_upperHalfSpace_iff {u x : E} {η : ℝ} :
    x ∈ upperHalfSpace u η ↔ η ≤ ⟪u, x⟫ := by
  rw [upperHalfSpace, mem_halfSpace_iff, inner_neg_left, neg_le_neg_iff]

/-- The open upper half-space with normal `u` and offset `η` consists of the points `x`
with `η < ⟪u, x⟫`. -/
noncomputable def openUpperHalfSpace (u : E) (η : ℝ) : Set E :=
  openHalfSpace (-u) (-η)

/-- Membership in the open upper half-space is the strict inequality `η < ⟪u, x⟫`. -/
@[simp] theorem mem_openUpperHalfSpace_iff {u x : E} {η : ℝ} :
    x ∈ openUpperHalfSpace u η ↔ η < ⟪u, x⟫ := by
  rw [openUpperHalfSpace, mem_openHalfSpace_iff_inner_left, inner_neg_left, neg_lt_neg_iff]

end InnerProductSpace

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

/-- A single dot-product inequality defines a closed half-space. -/
lemma isClosed_setOf_dotProduct_le {n : Nat} (b : Fin n → Real) (β : Real) :
    IsClosed {x : Fin n → Real | x ⬝ᵥ b ≤ β} := by
  have hcont : Continuous fun x : Fin n → Real => x ⬝ᵥ b := by
    simpa using (continuous_id.dotProduct (continuous_const : Continuous fun _ : Fin n → Real => b))
  simpa [Set.preimage, Set.mem_Iic] using (isClosed_Iic.preimage hcont)

/-- The solution set of an arbitrary system of weak linear inequalities
`x ⬝ᵥ b i ≤ β i` is closed and convex. -/
theorem isClosed_and_convex_setOf_dotProduct_le (n : Nat) (I : Type*) (b : I → Fin n → Real)
    (β : I → Real) :
    IsClosed {x : Fin n → Real | ∀ i : I, x ⬝ᵥ b i ≤ β i} ∧
      Convex Real {x : Fin n → Real | ∀ i : I, x ⬝ᵥ b i ≤ β i} := by
  refine ⟨?_, convex_set_of_dotProduct_le n b β⟩
  rw [← Set.iInter_setOf]
  exact isClosed_iInter fun i => isClosed_setOf_dotProduct_le (b i) (β i)

/-- A closed coordinate half-space is either side of the level set of a nonzero normal,
including the boundary. -/
@[expose] def IsClosedHalfspace (n : Nat) (H : Set (Fin n → Real)) : Prop :=
  ∃ (b : Fin n → Real) (β : Real),
    b ≠ 0 ∧ (H = {x : Fin n → Real | x ⬝ᵥ b ≤ β} ∨ H = {x : Fin n → Real | β ≤ x ⬝ᵥ b})

/-- A supporting half-space to a convex set contains the set and meets it at a point
on the frontier of the half-space. -/
@[expose] def IsSupportingHalfspace (n : Nat) (C H : Set (Fin n → Real)) : Prop :=
  Convex Real C ∧ IsClosedHalfspace n H ∧ C ⊆ H ∧ ∃ x, x ∈ C ∧ x ∈ frontier H

/-- The homogeneous closed half-space `{x | x ⬝ᵥ b ≤ 0}` as a bundled `ConvexCone`. -/
@[expose] def dotProductNonposCone {n : Nat} (b : Fin n → Real) :
    ConvexCone Real (Fin n → Real) :=
  (IsConvexCone_dotProduct_le_zero n b).toConvexCone

/-- Membership in the homogeneous sublevel cone is the corresponding dot-product inequality. -/
@[simp] theorem mem_dotProductNonposCone {n : Nat} {b x : Fin n → Real} :
    x ∈ dotProductNonposCone b ↔ x ⬝ᵥ b ≤ 0 :=
  Iff.rfl

/-- A vertical half-space is the product of a closed coordinate half-space with the real line.
Its horizontal normal `b` is nonzero. -/
@[expose] def IsVerticalHalfSpace (n : Nat) (H : Set ((Fin n → Real) × Real)) : Prop :=
  ∃ (b : Fin n → Real) (β : Real),
    b ≠ 0 ∧ H = {p : (Fin n → Real) × Real | p.1 ⬝ᵥ b ≤ β}

/-- An upper half-space is the epigraph of the affine function `x ↦ x ⬝ᵥ b - β`. -/
@[expose] def IsUpperHalfSpace (n : Nat) (H : Set ((Fin n → Real) × Real)) : Prop :=
  ∃ (b : Fin n → Real) (β : Real),
    H = {p : (Fin n → Real) × Real | p.2 ≥ p.1 ⬝ᵥ b - β}

/-- A lower half-space is the hypograph of the affine function `x ↦ x ⬝ᵥ b - β`. -/
@[expose] def IsLowerHalfSpace (n : Nat) (H : Set ((Fin n → Real) × Real)) : Prop :=
  ∃ (b : Fin n → Real) (β : Real),
    H = {p : (Fin n → Real) × Real | p.2 ≤ p.1 ⬝ᵥ b - β}

/-- For a nonzero vector `b`, there exists an `x` with `x ⬝ᵥ b ≤ β`. -/
private lemma exists_dotProduct_le {n : Nat} (b : Fin n → Real) (hb : b ≠ 0) (β : Real) :
    ∃ x : Fin n → Real, x ⬝ᵥ b ≤ β := by
  obtain ⟨x, hx⟩ := exists_dotProduct_eq_of_ne_zero n b β hb
  exact ⟨x, hx.le⟩

/-- If `H` has a representation with `t = 0`, then it is a vertical half-space. -/
private lemma closedHalfSpace_isVertical_of_repr_t_eq_zero {n : Nat} {H : Set ((Fin n → Real) × Real)}
    {b : Fin n → Real} {t β : Real} (hnonzero : b ≠ 0 ∨ t ≠ 0) (ht : t = 0)
    (hrepr : H = {p : (Fin n → Real) × Real | p.1 ⬝ᵥ b + p.2 * t ≤ β}) :
    IsVerticalHalfSpace n H := by
  have hb : b ≠ 0 := by
    rcases hnonzero with hb | htne
    · exact hb
    · exfalso
      exact htne ht
  refine ⟨b, β, hb, ?_⟩
  refine hrepr.trans ?_
  ext p
  simp [ht]

/-- If `H = {p | p.1 ⬝ᵥ b + p.2 * t ≤ β}` with `t < 0`, then `H` is an upper half-space. -/
private lemma closedHalfSpace_isUpper_of_repr_t_neg {n : Nat} {H : Set ((Fin n → Real) × Real)}
    {b : Fin n → Real} {t β : Real} (ht : t < 0)
    (hrepr : H = {p : (Fin n → Real) × Real | p.1 ⬝ᵥ b + p.2 * t ≤ β}) :
    IsUpperHalfSpace n H := by
  refine ⟨(-(t⁻¹)) • b, -(β / t), ?_⟩
  ext p
  have h_aff :
      p.1 ⬝ᵥ ((-(t⁻¹)) • b) - (-(β / t)) = (β - p.1 ⬝ᵥ b) / t := by
    simp [dotProduct_smul, div_eq_mul_inv, sub_eq_add_neg]
    ring
  constructor
  · intro hp
    have hp' : p.1 ⬝ᵥ b + p.2 * t ≤ β := by simpa [hrepr] using hp
    have hp'' : p.2 * t ≤ β - p.1 ⬝ᵥ b := by linarith
    have hdiv : (β - p.1 ⬝ᵥ b) / t ≤ p.2 := (div_le_iff_of_neg ht).2 hp''
    have : p.1 ⬝ᵥ ((-(t⁻¹)) • b) - (-(β / t)) ≤ p.2 := by
      rw [h_aff]
      exact hdiv
    have : p.2 ≥ p.1 ⬝ᵥ ((-(t⁻¹)) • b) - (-(β / t)) := by
      simpa [ge_iff_le] using this
    exact this
  · intro hp
    have hp_le : p.1 ⬝ᵥ ((-(t⁻¹)) • b) - (-(β / t)) ≤ p.2 := by
      simpa [ge_iff_le] using hp
    have hdiv : (β - p.1 ⬝ᵥ b) / t ≤ p.2 := by
      rw [← h_aff]
      exact hp_le
    have hp'' : p.2 * t ≤ β - p.1 ⬝ᵥ b := (div_le_iff_of_neg ht).1 hdiv
    have : p.1 ⬝ᵥ b + p.2 * t ≤ β := by linarith
    simpa [hrepr] using this

/-- If `H = {p | p.1 ⬝ᵥ b + p.2 * t ≤ β}` with `0 < t`, then `H` is a lower half-space. -/
private lemma closedHalfSpace_isLower_of_repr_t_pos {n : Nat} {H : Set ((Fin n → Real) × Real)}
    {b : Fin n → Real} {t β : Real} (ht : 0 < t)
    (hrepr : H = {p : (Fin n → Real) × Real | p.1 ⬝ᵥ b + p.2 * t ≤ β}) :
    IsLowerHalfSpace n H := by
  refine ⟨(-(t⁻¹)) • b, -(β / t), ?_⟩
  ext p
  have h_aff :
      p.1 ⬝ᵥ ((-(t⁻¹)) • b) - (-(β / t)) = (β - p.1 ⬝ᵥ b) / t := by
    simp [dotProduct_smul, div_eq_mul_inv, sub_eq_add_neg]
    ring
  constructor
  · intro hp
    have hp' : p.1 ⬝ᵥ b + p.2 * t ≤ β := by simpa [hrepr] using hp
    have hp'' : p.2 * t ≤ β - p.1 ⬝ᵥ b := by linarith
    have hdiv : p.2 ≤ (β - p.1 ⬝ᵥ b) / t := (le_div_iff₀ ht).2 hp''
    have : p.2 ≤ p.1 ⬝ᵥ ((-(t⁻¹)) • b) - (-(β / t)) := by
      rw [h_aff]
      exact hdiv
    exact this
  · intro hp
    have hdiv : p.2 ≤ (β - p.1 ⬝ᵥ b) / t := by
      rw [← h_aff]
      exact hp
    have hp'' : p.2 * t ≤ β - p.1 ⬝ᵥ b := (le_div_iff₀ ht).1 hdiv
    have : p.1 ⬝ᵥ b + p.2 * t ≤ β := by linarith
    simpa [hrepr] using this

/-- The three half-space types (vertical, upper, lower) are pairwise incompatible. -/
lemma halfSpaceTypes_pairwise_disjoint {n : Nat} {H : Set ((Fin n → Real) × Real)} :
    (¬ (IsVerticalHalfSpace n H ∧ IsUpperHalfSpace n H)) ∧
      (¬ (IsVerticalHalfSpace n H ∧ IsLowerHalfSpace n H)) ∧
        (¬ (IsUpperHalfSpace n H ∧ IsLowerHalfSpace n H)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hV, hU⟩
    rcases hV with ⟨b, β, hb, hHb⟩
    rcases hU with ⟨b', β', hHb'⟩
    rcases exists_dotProduct_le b hb β with ⟨x, hx⟩
    let μ : Real := (x ⬝ᵥ b' - β') - 1
    have hin : ((x, μ) : (Fin n → Real) × Real) ∈ H := by
      rw [hHb]
      simpa using hx
    have hout : ((x, μ) : (Fin n → Real) × Real) ∉ H := by
      rw [hHb']
      have : ¬ (μ ≥ x ⬝ᵥ b' - β') := by
        dsimp [μ]
        linarith
      simpa [Set.mem_setOf_eq] using this
    exact hout hin
  · rintro ⟨hV, hL⟩
    rcases hV with ⟨b, β, hb, hHb⟩
    rcases hL with ⟨b', β', hHb'⟩
    rcases exists_dotProduct_le b hb β with ⟨x, hx⟩
    let μ : Real := (x ⬝ᵥ b' - β') + 1
    have hin : ((x, μ) : (Fin n → Real) × Real) ∈ H := by
      rw [hHb]
      simpa using hx
    have hout : ((x, μ) : (Fin n → Real) × Real) ∉ H := by
      rw [hHb']
      have : ¬ (μ ≤ x ⬝ᵥ b' - β') := by
        dsimp [μ]
        linarith
      simpa [Set.mem_setOf_eq] using this
    exact hout hin
  · rintro ⟨hU, hL⟩
    rcases hU with ⟨bU, βU, hHU⟩
    rcases hL with ⟨bL, βL, hHL⟩
    let g : Real := (0 : Fin n → Real) ⬝ᵥ bU - βU
    let h : Real := (0 : Fin n → Real) ⬝ᵥ bL - βL
    let μ : Real := max g (h + 1)
    have hin : ((0, μ) : (Fin n → Real) × Real) ∈ H := by
      rw [hHU]
      dsimp [μ, g]
      exact le_max_left _ _
    have hout : ((0, μ) : (Fin n → Real) × Real) ∉ H := by
      rw [hHL]
      have h1 : h + 1 ≤ μ := by
        dsimp [μ]
        exact le_max_right _ _
      have hhμ : h < μ := by linarith [h1]
      have hhμ' := hhμ
      dsimp [h] at hhμ'
      have hhμ'' := hhμ'
      simp at hhμ''
      simp [Set.mem_setOf_eq]
      exact hhμ''
    exact hout hin

/-- A closed half-space with a nonzero product normal is exactly one of vertical, upper,
or lower relative to the real coordinate. -/
theorem closedHalfSpace_trichotomy (n : Nat) (H : Set ((Fin n → Real) × Real))
    (hH :
      ∃ (b : Fin n → Real) (t β : Real),
        (b ≠ 0 ∨ t ≠ 0) ∧
          H = {p : (Fin n → Real) × Real | p.1 ⬝ᵥ b + p.2 * t ≤ β}) :
    (IsVerticalHalfSpace n H ∨ IsUpperHalfSpace n H ∨ IsLowerHalfSpace n H) ∧
      ¬ (IsVerticalHalfSpace n H ∧ IsUpperHalfSpace n H) ∧
      ¬ (IsVerticalHalfSpace n H ∧ IsLowerHalfSpace n H) ∧
      ¬ (IsUpperHalfSpace n H ∧ IsLowerHalfSpace n H) := by
  rcases hH with ⟨b, t, β, hnonzero, hrepr⟩
  have htypes : IsVerticalHalfSpace n H ∨ IsUpperHalfSpace n H ∨ IsLowerHalfSpace n H := by
    rcases lt_trichotomy t 0 with ht | ht | ht
    · exact Or.inr (Or.inl (closedHalfSpace_isUpper_of_repr_t_neg (n := n) (ht := ht) hrepr))
    · exact Or.inl (closedHalfSpace_isVertical_of_repr_t_eq_zero (n := n)
        (hnonzero := hnonzero) (ht := ht) hrepr)
    · exact Or.inr (Or.inr (closedHalfSpace_isLower_of_repr_t_pos (n := n) (ht := ht) hrepr))
  have hdisj := halfSpaceTypes_pairwise_disjoint (n := n) (H := H)
  rcases hdisj with ⟨hVU, hrest⟩
  rcases hrest with ⟨hVL, hUL⟩
  refine ⟨htypes, ?_⟩
  refine ⟨hVU, ?_⟩
  exact ⟨hVL, hUL⟩
