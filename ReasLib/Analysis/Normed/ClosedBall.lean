/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yunxi Duan, Zaiwen Wen, Ziyu Wang, Xuanzhi Ren, Suwan Wu
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import ReasLib.Data.Real.Positive
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closed balls and thickenings in normed spaces

Euclidean closed balls can be obtained by translating and scaling the unit ball.
These representations describe neighborhoods, closure, and interior by thickening
sets. In a real normed space, two nonempty sets admit disjoint thickenings of a
common positive radius exactly when their pairwise distances have positive infimum.

The module also studies radial clipping into a closed ball and extends norm
minimality on the intersection with a ball centered at zero to the whole set.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Sections 6 and 11.
* Amir Beck, *First-Order Methods in Optimization*, Chapter 6.
* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Section 9.5.
* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 13.
-/

@[expose] public section

noncomputable section

open scoped Pointwise Topology

/-- The Euclidean unit ball consists of the vectors of norm at most one, equivalently
the points whose distance from zero is at most one. -/
def euclideanUnitBall (n : Nat) : Set (EuclideanSpace Real (Fin n)) :=
  {x | ‖x‖ ≤ (1 : Real)}

/-- The Euclidean unit ball consists of the points at distance at most one from zero. -/
theorem euclideanUnitBall_eq_dist (n : Nat) :
    euclideanUnitBall n = {x | dist x 0 ≤ (1 : Real)} := by
  ext x; simp [euclideanUnitBall, dist_eq_norm]

/-- The Euclidean unit ball `B` is a closed convex set. -/
theorem euclideanUnitBall_closed_convex (n : Nat) :
    IsClosed (euclideanUnitBall n) ∧ Convex Real (euclideanUnitBall n) := by
  have hball :
      euclideanUnitBall n =
        Metric.closedBall (0 : EuclideanSpace Real (Fin n)) (1 : Real) := by
    simpa [Metric.closedBall] using (euclideanUnitBall_eq_dist n)
  constructor
  · simpa [hball] using
      (Metric.isClosed_closedBall
        (x := (0 : EuclideanSpace Real (Fin n))) (ε := (1 : Real)))
  · simpa [hball] using
      (convex_closedBall (a := (0 : EuclideanSpace Real (Fin n))) (r := (1 : Real)))

/-- For any real radius, the metric closed ball centered at `a` is the translate by `a`
of the centered norm ball of that radius. -/
lemma euclidean_closedBall_eq_translate_left (n : Nat) (a : EuclideanSpace Real (Fin n))
    (ε : Real) :
    {x | dist x a ≤ ε} = Set.image (fun y => a + y) {y | ‖y‖ ≤ ε} := by
  ext x; constructor
  · intro hx
    refine ⟨x - a, ?_, ?_⟩
    · simpa [dist_eq_norm] using hx
    · simp
  · rintro ⟨y, hy, rfl⟩
    have hsub : (a + y) - a = y := by
      simp
    calc
      dist (a + y) a = ‖y‖ := by
        simp [dist_eq_norm, hsub]
      _ ≤ ε := hy

/-- Scaling the unit ball by `ε ≥ 0` gives the radius-`ε` norm ball. -/
lemma euclidean_normBall_eq_smul_unitBall (n : Nat) (ε : Real) (hε : 0 ≤ ε) :
    {y | ‖y‖ ≤ ε} = ε • euclideanUnitBall n := by
  have hunit :
      euclideanUnitBall n =
        Metric.closedBall (0 : EuclideanSpace Real (Fin n)) (1 : Real) := by
    simpa [Metric.closedBall] using (euclideanUnitBall_eq_dist n)
  calc
    {y | ‖y‖ ≤ ε}
        = Metric.closedBall (0 : EuclideanSpace Real (Fin n)) ε := by
            ext y; simp [Metric.closedBall, dist_eq_norm]
    _ = ε • Metric.closedBall (0 : EuclideanSpace Real (Fin n)) (1 : Real) := by
            symm
            simpa using
              (smul_unitClosedBall_of_nonneg (E := EuclideanSpace Real (Fin n)) (r := ε) hε)
    _ = ε • euclideanUnitBall n := by
            simp [hunit]

/-- A point in the Euclidean unit ball scaled by a nonnegative radius `ε` has norm at most `ε`. -/
lemma norm_le_of_mem_smul_unitBall {n : Nat} {ε : Real} (hε : 0 ≤ ε)
    {v : EuclideanSpace Real (Fin n)} (hv : v ∈ ε • euclideanUnitBall n) : ‖v‖ ≤ ε := by
  rw [← euclidean_normBall_eq_smul_unitBall n ε hε] at hv
  exact hv

/-- A vector of norm at most a positive radius `ε` belongs to the scaled Euclidean unit ball `ε • B`. -/
lemma mem_smul_unitBall_of_norm_le {n : Nat} {ε : Real} (hε : 0 < ε)
    {v : EuclideanSpace Real (Fin n)} (hv : ‖v‖ ≤ ε) :
    v ∈ ε • euclideanUnitBall n := by
  rw [← euclidean_normBall_eq_smul_unitBall n ε hε.le]
  exact hv

/-- Translating a scaled set by `a` gives the image of the original set under
`y ↦ a + ε • y`. -/
theorem Set.image_add_smul_set {R E : Type*} [Add E] [SMul R E]
    (a : E) (ε : R) (s : Set E) :
    (fun y ↦ a + y) '' (ε • s) = (fun y ↦ a + ε • y) '' s := by
  exact (Set.image_comp (fun y ↦ a + y) (fun y ↦ ε • y) s).symm

/-- For positive radius `ε`, the closed ball about `a` is the translate of the radius-`ε` norm
ball and the image of the unit ball under `y ↦ a + ε • y`. -/
theorem euclidean_closedBall_eq_translate (n : Nat) (a : EuclideanSpace Real (Fin n)) (ε : Real)
    (hε : 0 < ε) :
    {x | dist x a ≤ ε} = Set.image (fun y => a + y) {y | ‖y‖ ≤ ε} ∧
      Set.image (fun y => a + y) {y | ‖y‖ ≤ ε} =
        Set.image (fun y => a + ε • y) (euclideanUnitBall n) := by
  constructor
  · exact euclidean_closedBall_eq_translate_left n a ε
  · have hball : {y | ‖y‖ ≤ ε} = ε • euclideanUnitBall n :=
      euclidean_normBall_eq_smul_unitBall n ε (le_of_lt hε)
    calc
      Set.image (fun y => a + y) {y | ‖y‖ ≤ ε} =
          Set.image (fun y => a + y) (ε • euclideanUnitBall n) := by
            simp [hball]
      _ = Set.image (fun y => a + ε • y) (euclideanUnitBall n) := by
            simpa using (Set.image_add_smul_set a ε (euclideanUnitBall n))

/-- The translated scaled unit ball is the metric closed ball. -/
lemma translate_smul_unitBall_eq_closedBall (n : Nat) (a : EuclideanSpace Real (Fin n)) (ε : Real)
    (hε : 0 < ε) :
    (fun y => a + y) '' (ε • euclideanUnitBall n) = Metric.closedBall a ε := by
  have hunit : euclideanUnitBall n = Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    euclideanUnitBall_eq_dist n
  rw [hunit]
  exact affinity_unitClosedBall hε.le a

/-- For a nonnegative radius `ε`, the points within distance `ε` of some point of `C`
form both the union of the translated scaled unit balls and the Minkowski sum of `C`
with the scaled unit ball. -/
theorem euclidean_neighborhood_eq_iUnion_translate (n : Nat)
    (C : Set (EuclideanSpace Real (Fin n))) (ε : Real) (hε : 0 ≤ ε) :
    {x | ∃ y ∈ C, dist x y ≤ ε} =
        ⋃ y ∈ C, (fun z => y + z) '' (ε • euclideanUnitBall n) ∧
      (⋃ y ∈ C, (fun z => y + z) '' (ε • euclideanUnitBall n)) =
        C + ε • euclideanUnitBall n := by
  classical
  have hball : {z | ‖z‖ ≤ ε} = ε • euclideanUnitBall n :=
    euclidean_normBall_eq_smul_unitBall n ε hε
  constructor
  · ext x; constructor
    · rintro ⟨y, hyC, hdist⟩
      refine (Set.mem_iUnion₂).2 ?_
      refine ⟨y, hyC, ?_⟩
      have hx : x ∈ {x | dist x y ≤ ε} := hdist
      simpa [euclidean_closedBall_eq_translate_left, hball] using hx
    · intro hx
      rcases (Set.mem_iUnion₂).1 hx with ⟨y, hyC, hx⟩
      have hx' : x ∈ {x | dist x y ≤ ε} := by
        have hx'' :
            x ∈ Set.image (fun z => y + z) {z | ‖z‖ ≤ ε} := by
          simpa [hball] using hx
        simpa [euclidean_closedBall_eq_translate_left] using hx''
      exact ⟨y, hyC, hx'⟩
  · ext x; constructor
    · intro hx
      rcases (Set.mem_iUnion₂).1 hx with ⟨y, hyC, hx⟩
      rcases hx with ⟨z, hz, rfl⟩
      exact Set.mem_add.mpr ⟨y, hyC, z, hz, rfl⟩
    · intro hx
      rcases Set.mem_add.mp hx with ⟨y, hyC, z, hz, rfl⟩
      refine (Set.mem_iUnion₂).2 ?_
      exact ⟨y, hyC, ⟨z, hz, rfl⟩⟩

/-- The closure `cl C` of `C` can be expressed by
`cl C = ⋂ { C + ε B | ε > 0 }`. -/
theorem euclidean_closure_eq_iInter_thickening (n : Nat)
    (C : Set (EuclideanSpace Real (Fin n))) :
    closure C = ⋂ ε : {ε : Real // 0 < ε}, C + ε.1 • euclideanUnitBall n := by
  classical
  have hneigh (ε : Real) (hε : 0 ≤ ε) :
      {x | ∃ y ∈ C, dist x y ≤ ε} = C + ε • euclideanUnitBall n :=
    (euclidean_neighborhood_eq_iUnion_translate n C ε hε).1.trans
      (euclidean_neighborhood_eq_iUnion_translate n C ε hε).2
  ext x; constructor
  · intro hx
    refine Set.mem_iInter.mpr ?_
    intro ε
    have hx' := (Metric.mem_closure_iff).1 hx ε.1 ε.2
    rcases hx' with ⟨y, hyC, hdist⟩
    have hx'' : x ∈ {x | ∃ y ∈ C, dist x y ≤ ε.1} :=
      ⟨y, hyC, le_of_lt hdist⟩
    simpa [hneigh ε.1 (le_of_lt ε.2)] using hx''
  · intro hx
    refine (Metric.mem_closure_iff).2 ?_
    intro ε εpos
    have hx' : x ∈ C + (ε / 2) • euclideanUnitBall n := by
      exact (Set.mem_iInter.mp hx) ⟨ε / 2, by linarith⟩
    have hx'' : x ∈ {x | ∃ y ∈ C, dist x y ≤ ε / 2} := by
      simpa [hneigh (ε / 2) (by linarith)] using hx'
    rcases hx'' with ⟨y, hyC, hdist⟩
    refine ⟨y, hyC, ?_⟩
    exact lt_of_le_of_lt hdist (by linarith)

/-- The interior `int C` of `C` can be expressed by
`int C = { x | ∃ ε > 0, x + ε B ⊆ C }`. -/
theorem euclidean_interior_eq_setOf_exists_thickening (n : Nat)
    (C : Set (EuclideanSpace Real (Fin n))) :
    interior C =
      {x | ∃ ε : ℝ, 0 < ε ∧ (fun y => x + y) '' (ε • euclideanUnitBall n) ⊆ C} := by
  ext x
  constructor
  · intro hx
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx)
    refine ⟨ε / 2, half_pos hε, ?_⟩
    rw [translate_smul_unitBall_eq_closedBall n x (ε / 2) (half_pos hε)]
    exact (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
  · rintro ⟨ε, hε, hball⟩
    rw [translate_smul_unitBall_eq_closedBall n x ε hε] at hball
    exact mem_interior_iff_mem_nhds.2
      (Filter.mem_of_superset (Metric.closedBall_mem_nhds x hε) hball)

/-- A half-radius translated ball around `y` stays inside the translated ball around `x`
when `y` is within the half-radius ball around `x`. -/
lemma translate_smul_unitBall_subset_translate_smul_unitBall (n : Nat)
    {x y : EuclideanSpace Real (Fin n)} {ε : Real} (hε : 0 < ε)
    (hy : y ∈ (fun v => x + v) '' ((ε / 2) • euclideanUnitBall n)) :
    (fun v => y + v) '' ((ε / 2) • euclideanUnitBall n) ⊆
      (fun v => x + v) '' (ε • euclideanUnitBall n) := by
  have hε2 : 0 < ε / 2 := by linarith [hε]
  have hball_x :
      (fun v => x + v) '' ((ε / 2) • euclideanUnitBall n) =
        Metric.closedBall x (ε / 2) := by
    simpa using (translate_smul_unitBall_eq_closedBall n x (ε / 2) hε2)
  have hball_y :
      (fun v => y + v) '' ((ε / 2) • euclideanUnitBall n) =
        Metric.closedBall y (ε / 2) := by
    simpa using (translate_smul_unitBall_eq_closedBall n y (ε / 2) hε2)
  have hball_x_big :
      (fun v => x + v) '' (ε • euclideanUnitBall n) =
        Metric.closedBall x ε := by
    simpa using (translate_smul_unitBall_eq_closedBall n x ε hε)
  have hy' : y ∈ Metric.closedBall x (ε / 2) := by
    simpa [hball_x] using hy
  have hy_dist : dist y x ≤ ε / 2 := (Metric.mem_closedBall.1 hy')
  have hsubset : Metric.closedBall y (ε / 2) ⊆ Metric.closedBall x ε := by
    refine Metric.closedBall_subset_closedBall' ?_
    have hsum : ε / 2 + dist y x ≤ ε / 2 + ε / 2 := by
      simpa [add_comm] using (add_le_add_left hy_dist (ε / 2))
    calc
      ε / 2 + dist y x ≤ ε / 2 + ε / 2 := hsum
      _ = ε := by ring
  intro z hz
  have hz' : z ∈ Metric.closedBall y (ε / 2) := by
    simpa [hball_y] using hz
  have hz'' : z ∈ Metric.closedBall x ε := hsubset hz'
  simpa [hball_x_big] using hz''

/-- A norm minimizer on the intersection of a set in the Euclidean plane with a closed ball
centered at zero also minimizes the norm on the entire set. -/
theorem Set.norm_le_of_min_on_closedBall_inter
    {S : Set (EuclideanSpace ℝ (Fin 2))} {r : ℝ} {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ Metric.closedBall 0 r ∩ S)
    (hu_min : ∀ v ∈ Metric.closedBall 0 r ∩ S, ‖u‖ ≤ ‖v‖) :
    ∀ v ∈ S, ‖u‖ ≤ ‖v‖ := by
  intro v hv
  by_cases hv_ball : v ∈ Metric.closedBall 0 r
  · -- Inside the closed ball, the original slice minimality applies directly.
    exact hu_min v ⟨hv_ball, hv⟩
  · have hu_le : ‖u‖ ≤ r := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hu.1
    have hr_lt : r < ‖v‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hv_ball
    exact hu_le.trans hr_lt.le

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For a point outside a closed ball of nonnegative radius, radial truncation along
the ray from the center gives a point in the ball. -/
lemma radial_retraction_mem_closedBall_of_lt_norm
    (c x : E) (r : ℝ) (hr : 0 ≤ r) (hx : r < ‖x - c‖) :
    c + (r / ‖x - c‖) • (x - c) ∈ Metric.closedBall c r := by
  have hnorm_pos : 0 < ‖x - c‖ := by
    linarith
  -- Compute the radius of the radial truncation directly from the scalar factor.
  rw [Metric.mem_closedBall, dist_eq_norm]
  calc
    ‖(c + (r / ‖x - c‖) • (x - c)) - c‖ = ‖(r / ‖x - c‖) • (x - c)‖ := by
      abel_nf
    _ = |r / ‖x - c‖| * ‖x - c‖ := by
      rw [norm_smul, Real.norm_eq_abs]
    _ = (r / ‖x - c‖) * ‖x - c‖ := by
      rw [abs_of_nonneg]
      exact div_nonneg hr hnorm_pos.le
    _ = r := by
      field_simp [hnorm_pos.ne']
  exact le_rfl

/-- For a point outside a closed ball of nonnegative radius, the radial truncation
is at least as close as any point of the ball. -/
lemma radial_retraction_distance_le_of_mem_closedBall
    (c x y : E) (r : ℝ) (hr : 0 ≤ r) (hy : y ∈ Metric.closedBall c r) (hx : r < ‖x - c‖) :
    ‖x - (c + (r / ‖x - c‖) • (x - c))‖ ≤ ‖x - y‖ := by
  have hnorm_pos : 0 < ‖x - c‖ := by
    linarith
  have hxp : ‖x - (c + (r / ‖x - c‖) • (x - c))‖ = ‖x - c‖ - r := by
    have hrepr :
        x - (c + (r / ‖x - c‖) • (x - c)) = (1 - r / ‖x - c‖) • (x - c) := by
      calc
        x - (c + (r / ‖x - c‖) • (x - c)) = (x - c) - (r / ‖x - c‖) • (x - c) := by
          abel_nf
        _ = (1 - r / ‖x - c‖) • (x - c) := by
          calc
            (x - c) - (r / ‖x - c‖) • (x - c) =
                (1 : ℝ) • (x - c) + (-(r / ‖x - c‖)) • (x - c) := by
                  rw [one_smul, sub_eq_add_neg, neg_smul]
            _ = (1 + -(r / ‖x - c‖)) • (x - c) := by
              rw [← add_smul]
            _ = (1 - r / ‖x - c‖) • (x - c) := by
              ring_nf
    have habs : |1 - r / ‖x - c‖| = 1 - r / ‖x - c‖ := by
      apply abs_of_nonneg
      have hdiv : r / ‖x - c‖ < 1 := by
        rw [div_lt_iff₀ hnorm_pos]
        linarith
      linarith
    -- The correction stays on the ray through `x - c`, so its norm collapses to a scalar identity.
    rw [hrepr, norm_smul, Real.norm_eq_abs, habs]
    have hscalar : (1 - r / ‖x - c‖) * ‖x - c‖ = ‖x - c‖ - r := by
      field_simp [hnorm_pos.ne']
    simpa using hscalar
  have hy_le : ‖y - c‖ ≤ r := by
    simpa [Metric.mem_closedBall, dist_eq_norm, dist_comm, norm_sub_rev] using hy
  have htriangle : ‖x - c‖ ≤ ‖x - y‖ + ‖y - c‖ := by
    -- Compare `x - c` with the decomposition through the feasible competitor `y`.
    calc
      ‖x - c‖ = ‖(x - y) + (y - c)‖ := by
        abel_nf
      _ ≤ ‖x - y‖ + ‖y - c‖ := norm_add_le _ _
  have hlower : ‖x - c‖ - r ≤ ‖x - y‖ := by
    linarith
  rw [hxp]
  exact hlower

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `radial_ball_clip μ x` is the radial projection of `x` onto the
closed ball of radius `μ`. -/
def radial_ball_clip (μ : PosReal) (x : E) : E :=
  if ‖x‖ ≤ μ then x else ((μ : ℝ) / ‖x‖) • x

/-- The clipping map is the usual radial retraction written with
`max ‖x‖ μ`. -/
theorem radial_ball_clip_eq_radial_retraction (μ : PosReal) (x : E) :
    radial_ball_clip μ x = ((μ : ℝ) / max ‖x‖ μ) • x := by
  -- Split into the inside and outside branches of the closed ball.
  by_cases hx : ‖x‖ ≤ μ
  · rw [radial_ball_clip, ite_eq_left hx, max_eq_right hx]
    rw [div_self (show (μ : ℝ) ≠ 0 by exact ne_of_gt μ.2), one_smul]
  · have hlt : μ < ‖x‖ := lt_of_not_ge hx
    rw [radial_ball_clip, ite_eq_right hx, max_eq_left (le_of_lt hlt)]

/-- Radial clipping is the identity minus the radial shrinkage factor
from the norm proximal formula. -/
theorem radial_ball_clip_eq_sub_shrinkage (μ : PosReal) (x : E) :
    radial_ball_clip μ x = x - (1 - (μ : ℝ) / max ‖x‖ μ) • x := by
  -- Rewrite the clip as the radial retraction and simplify the scalar coefficient.
  rw [radial_ball_clip_eq_radial_retraction]
  calc
    ((μ : ℝ) / max ‖x‖ μ) • x = (1 - (1 - (μ : ℝ) / max ‖x‖ μ)) • x := by
      ring_nf
    _ = x - (1 - (μ : ℝ) / max ‖x‖ μ) • x := by
      rw [sub_smul, one_smul]

end

/-- A translated dilate of a subset of `closedBall 0 R` lies in `closedBall x (r * R)`
for every nonnegative scale `r`. -/
theorem Metric.singleton_add_smul_subset_closedBall
    {d : ℕ} {C : Set (Fin d → ℝ)} {R r : ℝ}
    (hC : C ⊆ Metric.closedBall (0 : Fin d → ℝ) R) (hr : 0 ≤ r)
    (x : Fin d → ℝ) :
    ({x} : Set (Fin d → ℝ)) + r • C ⊆ Metric.closedBall x (r * R) := by
  -- Rewrite points in the translated dilate as `x + r • y` and bound the displacement from `x`.
  intro z hz
  rcases hz with ⟨u, hu, w, hw, rfl⟩
  simp only [Set.mem_singleton_iff] at hu
  subst u
  simp only [Set.mem_smul_set] at hw
  rcases hw with ⟨v, hv, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hvR : ‖v‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hC hv
  calc
    ‖x + r • v - x‖ = ‖r • v‖ := by simp
    _ = |r| * ‖v‖ := norm_smul _ _
    _ ≤ r * R := by
      rw [abs_of_nonneg hr]
      gcongr
