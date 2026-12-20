/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yifan Bai, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Ring.Action.Pointwise.Set
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
public import ReasLib.Analysis.Convex.Cone
public import ReasLib.Analysis.Convex.Homogenization

/-!
# Inverse addition of convex sets

The inverse sum of two sets is the union of intersections of their
dilates by nonnegative coefficients that sum to one. For convex sets,
it is the projection of the unit-height slice obtained by adding the
homogenization heights over a common vector. This description gives
convexity of the inverse sum.

For convex cones containing zero, inverse addition is intersection,
and Minkowski addition is the convex hull of the union.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 3.
-/

public section

open scoped Pointwise

section
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The inverse addition of two sets is the union of intersections of their dilates by two nonnegative real coefficients whose sum is one. -/
def inverseAddition (C1 C2 : Set E) : Set E :=
  ⋃₀ {S : Set E |
    ∃ r1 r2 : Real, 0 ≤ r1 ∧ 0 ≤ r2 ∧ r1 + r2 = 1 ∧
      S = (r1 • C1) ∩ (r2 • C2)}

/-- Membership in inverse addition is witnessed by nonnegative coefficients summing
to one and membership in both corresponding dilates. -/
theorem mem_inverseAddition_iff {C1 C2 : Set E} {x : E} :
    x ∈ inverseAddition C1 C2 ↔
      ∃ r1 r2 : ℝ, 0 ≤ r1 ∧ 0 ≤ r2 ∧ r1 + r2 = 1 ∧
        x ∈ r1 • C1 ∧ x ∈ r2 • C2 := by
  constructor
  · rintro ⟨S, ⟨r1, r2, hr1, hr2, hsum, rfl⟩, hx⟩
    exact ⟨r1, r2, hr1, hr2, hsum, hx.1, hx.2⟩
  · rintro ⟨r1, r2, hr1, hr2, hsum, hx1, hx2⟩
    exact ⟨_, ⟨r1, r2, hr1, hr2, hsum, rfl⟩, hx1, hx2⟩

/-- For two convex sets, the unit slice obtained by adding scalar coordinates
of the homogenizations at a common vector is the inverse addition of the sets. -/
theorem coneSet_inverseAddition_iff {C1 C2 : Set E}
    (_hC1 : Convex ℝ C1) (_hC2 : Convex ℝ C2) (x : E) :
    (let K1 := Set.homogenization C1
     let K2 := Set.homogenization C2
     let K : Set (ℝ × E) := {p |
       ∃ r1 r2 : ℝ, p.1 = r1 + r2 ∧ (r1, p.2) ∈ K1 ∧ (r2, p.2) ∈ K2}
     (1, x) ∈ K ↔ x ∈ inverseAddition C1 C2) := by
  rw [mem_inverseAddition_iff]
  constructor
  · rintro ⟨r1, r2, hsum, ⟨hr1, hx1⟩, ⟨hr2, hx2⟩⟩
    exact ⟨r1, r2, hr1, hr2, hsum.symm, hx1, hx2⟩
  · rintro ⟨r1, r2, hr1, hr2, hsum, hx1, hx2⟩
    exact ⟨r1, r2, hsum.symm, ⟨hr1, hx1⟩, ⟨hr2, hx2⟩⟩

/-- Inverse addition is the union, over `0 ≤ r ≤ 1`, of the intersection of
`(1 - r) • C1` and `r • C2`. -/
theorem inverseAddition_eq_iUnion (C1 C2 : Set E) :
    inverseAddition C1 C2 = ⋃ r ∈ Set.Icc (0 : ℝ) 1, ((1 - r) • C1) ∩ (r • C2) := by
  ext x
  simp only [mem_inverseAddition_iff, Set.mem_iUnion, Set.mem_Icc, Set.mem_inter_iff]
  constructor
  · rintro ⟨r1, r2, hr1, hr2, hsum, hx1, hx2⟩
    have hr2' : r2 ≤ 1 := by linarith
    have hr1' : r1 = 1 - r2 := by linarith
    exact ⟨r2, ⟨hr2, hr2'⟩, hr1' ▸ hx1, hx2⟩
  · rintro ⟨r, ⟨hr0, hr1⟩, hx1, hx2⟩
    exact ⟨1 - r, r, sub_nonneg.mpr hr1, hr0, sub_add_cancel 1 r, hx1, hx2⟩

/-- The inverse sum of two convex sets is the second-coordinate projection of the
height-one slice of the set obtained by adding their homogenization heights at a common vector. -/
theorem inverseAddition_eq_snd_image_unitSlice {C1 C2 : Set E}
    (hC1 : Convex ℝ C1) (hC2 : Convex ℝ C2) :
    (let K : Set (ℝ × E) := {p |
      ∃ r1 r2 : ℝ, p.1 = r1 + r2 ∧
        (r1, p.2) ∈ Set.homogenization C1 ∧ (r2, p.2) ∈ Set.homogenization C2}
     let H : Set (ℝ × E) := {p | p.1 = 1}
     inverseAddition C1 C2 = LinearMap.snd ℝ ℝ E '' (K ∩ H)) := by
  dsimp only
  ext x
  constructor
  · intro hx
    exact ⟨(1, x), ⟨(coneSet_inverseAddition_iff hC1 hC2 x).2 hx, rfl⟩, rfl⟩
  · rintro ⟨⟨r, y⟩, hp, rfl⟩
    have hr : r = 1 := hp.2
    subst r
    exact (coneSet_inverseAddition_iff hC1 hC2 y).1 hp.1

/-- For two convex sets, adding their homogenization heights at a common vector
and restricting the sum of the heights to one gives a convex set of lifted points. -/
theorem Convex.inverseAddition_unitSlice {C1 C2 : Set E}
    (hC1 : Convex ℝ C1) (hC2 : Convex ℝ C2) :
    (let K : Set (ℝ × E) := {p |
      ∃ r1 r2 : ℝ, p.1 = r1 + r2 ∧
        (r1, p.2) ∈ Set.homogenization C1 ∧ (r2, p.2) ∈ Set.homogenization C2}
     let H : Set (ℝ × E) := {p | p.1 = 1}
     Convex ℝ (K ∩ H)) :=
  (convex_coneSet_inverseAddition hC1 hC2).inter
    (convex_hyperplane (LinearMap.fst ℝ ℝ E).isLinear 1)

/-- The inverse sum of two convex sets is convex. -/
theorem Convex.inverseAddition {C1 C2 : Set E}
    (hC1 : Convex ℝ C1) (hC2 : Convex ℝ C2) :
    Convex ℝ (_root_.inverseAddition C1 C2) := by
  rw [inverseAddition_eq_snd_image_unitSlice hC1 hC2]
  exact (hC1.inverseAddition_unitSlice hC2).linear_image (LinearMap.snd ℝ ℝ E)

/-- The inverse addition of the carriers of two convex cones containing zero is their
intersection. -/
theorem ConvexCone.inverseAddition_eq_inter (K1 K2 : ConvexCone ℝ E)
    (h0K1 : 0 ∈ K1) (h0K2 : 0 ∈ K2) :
    inverseAddition (K1 : Set E) (K2 : Set E) = (K1 : Set E) ∩ (K2 : Set E) := by
  ext x
  rw [mem_inverseAddition_iff, Set.mem_inter_iff]
  constructor
  · rintro ⟨r1, r2, hr1, hr2, -, hx1, hx2⟩
    refine ⟨?_, ?_⟩
    · rcases Set.mem_smul_set.mp hx1 with ⟨y, hy, rfl⟩
      exact K1.smul_mem_of_nonneg h0K1 hr1 hy
    · rcases Set.mem_smul_set.mp hx2 with ⟨y, hy, rfl⟩
      exact K2.smul_mem_of_nonneg h0K2 hr2 hy
  · rintro ⟨hx1, hx2⟩
    have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    have htwo : (0 : ℝ) < 2 := by norm_num
    have hmul : (1 / 2 : ℝ) * 2 = 1 := by norm_num
    have hscale : (1 / 2 : ℝ) • ((2 : ℝ) • x) = x := by
      rw [smul_smul, hmul, one_smul]
    exact ⟨1 / 2, 1 / 2, hhalf, hhalf, hsum,
      Set.mem_smul_set.mpr ⟨_, K1.smul_mem htwo hx1, hscale⟩,
      Set.mem_smul_set.mpr ⟨_, K2.smul_mem htwo hx2, hscale⟩⟩

/-- For convex cones containing zero, the Minkowski sum is the convex hull of their union,
and inverse addition is their intersection. -/
theorem ConvexCone.add_eq_convexHull_union_and_inverseAddition_eq_inter
    (K1 K2 : ConvexCone ℝ E) (h0K1 : 0 ∈ K1) (h0K2 : 0 ∈ K2) :
    (K1 : Set E) + (K2 : Set E) = convexHull ℝ ((K1 : Set E) ∪ (K2 : Set E)) ∧
      inverseAddition (K1 : Set E) (K2 : Set E) = (K1 : Set E) ∩ (K2 : Set E) := by
  refine ⟨?_, K1.inverseAddition_eq_inter K2 h0K1 h0K2⟩
  rw [K1.convex.convexHull_union K2.convex ⟨0, h0K1⟩ ⟨0, h0K2⟩,
    K1.convexJoin_eq_add K2 h0K1 h0K2]

end
