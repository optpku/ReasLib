module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Real.Basic

import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Algebra.Affine

/-!
# Segments in real vector spaces

Membership in closed segments of real vector spaces, characterized by a one-parameter
affine combination, and open segments with the left endpoint removed. Half-open segments
are affine images of the two half-open unit intervals.
-/

universe u

/-- Membership in the closed segment between two points of a real vector space is
characterized by the one-parameter affine combination `α • x + (1 - α) • y`, with
`α ∈ [0, 1]`. -/
public theorem mem_segment_iff_exists_real {E : Type u} [AddCommGroup E] [Module ℝ E] {x y z : E} :
    z ∈ segment ℝ x y ↔
      ∃ α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 ∧ α • x + (1 - α) • y = z := by
  rw [segment_symm ℝ x y, segment_eq_image ℝ y x, Set.mem_image]
  constructor
  · rintro ⟨α, hα, hz⟩
    exact ⟨α, hα, by simpa [add_comm] using hz⟩
  · rintro ⟨α, hα, hz⟩
    exact ⟨α, hα, by simpa [add_comm] using hz⟩

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- The open segment between two points with the left endpoint removed. -/
@[expose] public def openLineSegment (x y : E) : Set E :=
  openSegment ℝ x y \ {x}

/-- For distinct endpoints, removing the left endpoint does not change the open segment. -/
public theorem openLineSegment_eq_openSegment {x y : E} (hxy : x ≠ y) :
    openLineSegment x y = openSegment ℝ x y := by
  rw [openLineSegment, Set.diff_singleton_eq_self]
  simpa [left_mem_openSegment_iff] using hxy

/-- For distinct endpoints, membership in the endpoint-deleted open segment is characterized
by the affine combination `α • x + (1 - α) • y` with `α ∈ (0, 1)`. -/
public theorem mem_openLineSegment_iff {x y z : E} (hxy : x ≠ y) :
    z ∈ openLineSegment x y ↔
      ∃ α : ℝ, α ∈ Set.Ioo (0 : ℝ) 1 ∧ α • x + (1 - α) • y = z := by
  rw [openLineSegment_eq_openSegment hxy, openSegment_symm ℝ x y, openSegment_eq_image ℝ y x,
    Set.mem_image]
  constructor
  · rintro ⟨α, hα, hz⟩
    exact ⟨α, hα, by simpa [add_comm] using hz⟩
  · rintro ⟨α, hα, hz⟩
    exact ⟨α, hα, by simpa [add_comm] using hz⟩

/-- The endpoint-deleted open segment from a point to itself is empty. -/
public theorem openLineSegment_self (x : E) :
    openLineSegment x x = (∅ : Set E) := by
  simp [openLineSegment]

variable {X : Type u} [AddCommGroup X] [Module ℝ X]

/-- The half-open line segment `[x,y[` is the image of `[0,1)` under the affine line map
from `x` to `y`. -/
@[expose] public def closedOpenSegment (x y : X) : Set X :=
  AffineMap.lineMap x y '' Set.Ico (0 : ℝ) 1

/-- Membership in `closedOpenSegment x y` means lying on the affine line from `x` to `y`
with parameter in `[0,1)`. -/
public theorem mem_closedOpenSegment_iff {x y z : X} :
    z ∈ closedOpenSegment x y ↔
      ∃ t : ℝ, t ∈ Set.Ico (0 : ℝ) 1 ∧ AffineMap.lineMap x y t = z := by
  simp [closedOpenSegment]

/-- The half-open line segment `]x,y]` is the image of `(0,1]` under the affine line map
from `x` to `y`. -/
@[expose] public def openClosedSegment (x y : X) : Set X :=
  AffineMap.lineMap x y '' Set.Ioc (0 : ℝ) 1

/-- Membership in `openClosedSegment x y` means lying on the affine line from `x` to `y`
with parameter in `(0,1]`. -/
public theorem mem_openClosedSegment_iff {x y z : X} :
    z ∈ openClosedSegment x y ↔
      ∃ t : ℝ, t ∈ Set.Ioc (0 : ℝ) 1 ∧ AffineMap.lineMap x y t = z := by
  simp [openClosedSegment]

/-- Reversing the endpoints exchanges the open-closed segment `]x,y]` with the
closed-open segment `[y,x[` by reflecting the affine parameter. -/
public theorem openClosedSegment_eq_closedOpenSegment (x y : X) :
    openClosedSegment x y = closedOpenSegment y x := by
  ext z
  constructor
  · intro hz
    rcases mem_openClosedSegment_iff.mp hz with ⟨t, ht, htz⟩
    refine mem_closedOpenSegment_iff.mpr ⟨1 - t, ?_, ?_⟩
    · exact (Set.sub_mem_Ico_zero_iff_right : 1 - t ∈ Set.Ico (0 : ℝ) 1 ↔
        t ∈ Set.Ioc (0 : ℝ) 1).2 ht
    · exact (AffineMap.lineMap_apply_one_sub y x t).trans htz
  · intro hz
    rcases mem_closedOpenSegment_iff.mp hz with ⟨s, hs, hsz⟩
    refine mem_openClosedSegment_iff.mpr ⟨1 - s, ?_, ?_⟩
    · exact (Set.sub_mem_Ioc_zero_iff_right : 1 - s ∈ Set.Ioc (0 : ℝ) 1 ↔
        s ∈ Set.Ico (0 : ℝ) 1).2 hs
    · exact (AffineMap.lineMap_apply_one_sub x y s).trans hsz

end

/-- If a convex set contains a point and an extrapolation past it, it contains all
intermediate extrapolations, including both endpoints. -/
public theorem Convex.lineMap_mem_of_one_le_of_le
    {E : Type*} [AddCommGroup E] [Module ℝ E] {C : Set E} (hC : Convex ℝ C)
    {x z : E} (hz : z ∈ C) {μ₀ μ : ℝ} (hμ₀ : 1 < μ₀)
    (hμ₁ : 1 ≤ μ) (hμ : μ ≤ μ₀) (hmem : AffineMap.lineMap x z μ₀ ∈ C) :
    AffineMap.lineMap x z μ ∈ C := by
  let t : ℝ := (μ₀ - μ) / (μ₀ - 1)
  have hden : 0 < μ₀ - 1 := sub_pos.mpr hμ₀
  have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hμ) hden.le, (div_le_one hden).2 (by linarith)⟩
  have h := hC.lineMap_mem hmem hz ht
  rw [AffineMap.lineMap_lineMap_left] at h
  have hparam : 1 - (1 - t) * (1 - μ₀) = μ := by
    dsimp [t]
    field_simp [hden.ne'] <;> ring
  rwa [hparam] at h

open Filter in
/-- In a real normed space, the convex combinations with weight `1 / (n + 2)` on `x`
and complementary weight on `y` converge to the right endpoint `y`. -/
public theorem tendsto_reciprocal_convex_combination_to_right
    {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H] (x y : H) :
    Tendsto (fun n : ℕ ↦ (1 / (n + 2 : ℝ)) • x + (1 - 1 / (n + 2 : ℝ)) • y) atTop (nhds y) := by
  have hbase : Tendsto (fun n : ℕ ↦ 1 / (n + 1 : ℝ)) atTop (nhds (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hrecip : Tendsto (fun n : ℕ ↦ 1 / (n + 2 : ℝ)) atTop (nhds (0 : ℝ)) := by
    convert hbase.comp (tendsto_add_atTop_nat 1) using 1
    funext n
    change 1 / (n + 2 : ℝ) = 1 / ((↑(n + 1) : ℝ) + 1)
    simp only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
  have hline := (tendsto_const_nhds (x := y)).lineMap (tendsto_const_nhds (x := x)) hrecip
  rw [AffineMap.lineMap_apply_zero] at hline
  simpa only [AffineMap.lineMap_apply_module, add_comm] using hline
