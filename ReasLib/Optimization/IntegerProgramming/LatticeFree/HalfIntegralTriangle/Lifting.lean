/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.ContinuousRelaxationGauge
public import ReasLib.Optimization.IntegerProgramming.GomoryJohnsonLifting.Touching
public import ReasLib.Optimization.IntegerProgramming.LatticeFree.HalfIntegralTriangle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The unique minimal lifting for a half-integral triangle

The gauge of the shifted triangle gives a valid function for the continuous
relaxation. The four boundary lattice points determine spindles whose union
is exactly the set where a minimal lifting agrees with the gauge.

Integer translates of this union cover the plane. It follows that the
lattice-periodic function obtained by taking the infimum of gauge values
over integer translates is the unique minimal lifting.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 6.5.
-/

public section

namespace LatticeFreeTriangle.HalfIntegral

/-- The gauge of the shifted triangle is valid for the continuous relaxation at `center`. -/
lemma cutGauge_isContinuousValid :
    IsValidFunctionForContinuousInfiniteRelaxation center cutGauge := by
  -- Apply the general gauge-validity theorem to the closed lattice-free triangle.
  simpa [cutGauge, shiftedTriangle, add_comm] using
    IsValidFunctionForContinuousInfiniteRelaxation.gauge_translate triangle center
      isClosed_triangle (convex_convexHull ℝ _)
      is_lattice_free_triangle center_mem_interior

/-- The spindle at `boundaryPoint i` consists of displacements whose gauge and complementary
displacement gauge sum to one. -/
@[expose] def spindle
    (i : Fin 4) : Set (Fin 2 → ℝ) :=
  {r : (Fin 2 → ℝ) |
    cutGauge r +
        cutGauge (boundaryPoint i - center - r) =
      1}

/-- Membership in `spindle i` is exactly the standard spindle equality
for the boundary lattice point `boundaryPoint i`. -/
theorem mem_spindle_iff
    {i : Fin 4} {r : Fin 2 → ℝ} :
    r ∈ spindle i ↔
      cutGauge r +
        cutGauge (boundaryPoint i - center - r) =
        1 :=
  Iff.rfl

/-- The spindle inequalities for the boundary lattice point `(0, 0)`. -/
@[expose] def spindle00 : Set (Fin 2 → ℝ) :=
  {r : (Fin 2 → ℝ) |
    0 ≤ r 0 - (2 : ℝ) * r 1 ∧
      r 0 - (2 : ℝ) * r 1 ≤ (1 / 2 : ℝ) ∧
        (-(3 / 2 : ℝ)) ≤ r 0 + (2 : ℝ) * r 1 ∧
          r 0 + (2 : ℝ) * r 1 ≤ 0}

/-- The spindle inequalities for the boundary lattice point `(1, 0)`. -/
@[expose] def spindle10 : Set (Fin 2 → ℝ) :=
  {r : (Fin 2 → ℝ) |
    0 ≤ r 0 - (2 : ℝ) * r 1 ∧
      r 0 - (2 : ℝ) * r 1 ≤ (3 / 2 : ℝ) ∧
        (-(1 / 2 : ℝ)) ≤ r 0 + (2 : ℝ) * r 1 ∧
          r 0 + (2 : ℝ) * r 1 ≤ 0}

/-- The spindle inequalities for the boundary lattice point `(0, 1)`. -/
@[expose] def spindle01 : Set (Fin 2 → ℝ) :=
  {r : (Fin 2 → ℝ) |
    (-(3 / 2 : ℝ)) ≤ r 0 - (2 : ℝ) * r 1 ∧
      r 0 - (2 : ℝ) * r 1 ≤ 0 ∧
        (-(1 / 2 : ℝ)) ≤ r 0 ∧
          r 0 ≤ 0}

/-- The spindle inequalities for the boundary lattice point `(1, 1)`. -/
@[expose] def spindle11 : Set (Fin 2 → ℝ) :=
  {r : (Fin 2 → ℝ) |
    0 ≤ r 0 ∧
      r 0 ≤ (1 / 2 : ℝ) ∧
        0 ≤ r 0 + (2 : ℝ) * r 1 ∧
          r 0 + (2 : ℝ) * r 1 ≤ (3 / 2 : ℝ)}

/-- Unfolding `spindle i` gives the explicit spindle inequalities for
the `i`-th boundary lattice point. -/
theorem spindle_apply
    (i : Fin 4) :
    spindle i =
      match i.1 with
      | 0 => spindle00
      | 1 => spindle10
      | 2 => spindle01
      | _ => spindle11 := by
  fin_cases i
  · ext r
    simp only [spindle, spindle00,
      Set.mem_ofPred_eq]
    let s : (Fin 2 → ℝ) := boundaryPoint 0 - center - r
    change cutGauge r + cutGauge s = 1 ↔ _
    rw [cutGauge_apply, cutGauge_apply]
    change facetMax r + facetMax s = 1 ↔ _
    have hlinear : (-2 : ℝ) * r 1 + (-2 : ℝ) * s 1 = 1 := by
      simp [s, boundaryPoint, center, Matrix.vecHead, Matrix.vecTail]
      ring
    constructor
    · intro hsum
      have hrLower : (-2 : ℝ) * r 1 ≤ facetMax r :=
        le_trans (le_max_left _ _) (le_max_left _ _)
      have hsLower : (-2 : ℝ) * s 1 ≤ facetMax s :=
        le_trans (le_max_left _ _) (le_max_left _ _)
      have hrActive : facetMax r = (-2 : ℝ) * r 1 := by linarith
      have hsActive : facetMax s = (-2 : ℝ) * s 1 := by linarith
      rcases (facetMax_eq_bottom_iff r).1 hrActive with ⟨hr0, hr1⟩
      rcases (facetMax_eq_bottom_iff s).1 hsActive with ⟨hs0, hs1⟩
      simp [s, boundaryPoint, center, Matrix.vecHead, Matrix.vecTail] at hs0 hs1
      refine ⟨hr0, ?_, ?_, hr1⟩
      · linarith
      · linarith
    · rintro ⟨hr0, hr0', hr1', hr1⟩
      have hrActive := (facetMax_eq_bottom_iff r).2 ⟨hr0, hr1⟩
      have hsActive : facetMax s = (-2 : ℝ) * s 1 := by
        apply (facetMax_eq_bottom_iff s).2
        constructor <;>
          simp [s, boundaryPoint, center, Matrix.vecHead, Matrix.vecTail] <;> linarith
      rw [hrActive, hsActive, hlinear]
  · ext r
    simp only [spindle, spindle10,
      Set.mem_ofPred_eq]
    let s : (Fin 2 → ℝ) := boundaryPoint 1 - center - r
    change cutGauge r + cutGauge s = 1 ↔ _
    rw [cutGauge_apply, cutGauge_apply]
    change facetMax r + facetMax s = 1 ↔ _
    have hlinear : (-2 : ℝ) * r 1 + (-2 : ℝ) * s 1 = 1 := by
      simp [s, boundaryPoint, center, Matrix.vecHead, Matrix.vecTail]
      ring
    constructor
    · intro hsum
      have hrLower : (-2 : ℝ) * r 1 ≤ facetMax r :=
        le_trans (le_max_left _ _) (le_max_left _ _)
      have hsLower : (-2 : ℝ) * s 1 ≤ facetMax s :=
        le_trans (le_max_left _ _) (le_max_left _ _)
      have hrActive : facetMax r = (-2 : ℝ) * r 1 := by linarith
      have hsActive : facetMax s = (-2 : ℝ) * s 1 := by linarith
      rcases (facetMax_eq_bottom_iff r).1 hrActive with ⟨hr0, hr1⟩
      rcases (facetMax_eq_bottom_iff s).1 hsActive with ⟨hs0, hs1⟩
      simp [s, boundaryPoint, center, Matrix.vecHead, Matrix.vecTail] at hs0 hs1
      refine ⟨hr0, ?_, ?_, hr1⟩
      · linarith
      · linarith
    · rintro ⟨hr0, hr0', hr1', hr1⟩
      have hrActive := (facetMax_eq_bottom_iff r).2 ⟨hr0, hr1⟩
      have hsActive : facetMax s = (-2 : ℝ) * s 1 := by
        apply (facetMax_eq_bottom_iff s).2
        constructor <;>
          simp [s, boundaryPoint, center, Matrix.vecHead, Matrix.vecTail] <;> linarith
      rw [hrActive, hsActive, hlinear]
  · ext r
    simp only [spindle, spindle01,
      Set.mem_ofPred_eq]
    let s : (Fin 2 → ℝ) := boundaryPoint 2 - center - r
    change cutGauge r + cutGauge s = 1 ↔ _
    rw [cutGauge_apply, cutGauge_apply]
    change facetMax r + facetMax s = 1 ↔ _
    have hlinear :
        ((-((4 / 3 : ℝ))) * r 0 + (2 / 3 : ℝ) * r 1) +
            ((-((4 / 3 : ℝ))) * s 0 + (2 / 3 : ℝ) * s 1) = 1 := by
      simp [s, boundaryPoint, center, Matrix.vecHead, Matrix.vecTail]
      ring
    constructor
    · intro hsum
      have hrLower :
          (-((4 / 3 : ℝ))) * r 0 + (2 / 3 : ℝ) * r 1 ≤ facetMax r :=
        le_trans (le_max_right _ _) (le_max_left _ _)
      have hsLower :
          (-((4 / 3 : ℝ))) * s 0 + (2 / 3 : ℝ) * s 1 ≤ facetMax s :=
        le_trans (le_max_right _ _) (le_max_left _ _)
      have hrActive : facetMax r =
          (-((4 / 3 : ℝ))) * r 0 + (2 / 3 : ℝ) * r 1 := by linarith
      have hsActive : facetMax s =
          (-((4 / 3 : ℝ))) * s 0 + (2 / 3 : ℝ) * s 1 := by linarith
      rcases (facetMax_eq_left_iff r).1 hrActive with ⟨hr0, hr1⟩
      rcases (facetMax_eq_left_iff s).1 hsActive with ⟨hs0, hs1⟩
      simp [s, boundaryPoint, center, Matrix.vecHead, Matrix.vecTail] at hs0 hs1
      refine ⟨?_, hr0, ?_, hr1⟩
      · linarith
      · linarith
    · rintro ⟨hr0', hr0, hr1', hr1⟩
      have hrActive := (facetMax_eq_left_iff r).2 ⟨hr0, hr1⟩
      have hsActive : facetMax s =
          (-((4 / 3 : ℝ))) * s 0 + (2 / 3 : ℝ) * s 1 := by
        apply (facetMax_eq_left_iff s).2
        constructor <;>
          simp [s, boundaryPoint, center, Matrix.vecHead, Matrix.vecTail] <;> linarith
      rw [hrActive, hsActive, hlinear]
  · ext r
    simp only [spindle, spindle11,
      Set.mem_ofPred_eq]
    let s : (Fin 2 → ℝ) := boundaryPoint 3 - center - r
    change cutGauge r + cutGauge s = 1 ↔ _
    rw [cutGauge_apply, cutGauge_apply]
    change facetMax r + facetMax s = 1 ↔ _
    have hlinear :
        ((4 / 3 : ℝ) * r 0 + (2 / 3 : ℝ) * r 1) +
            ((4 / 3 : ℝ) * s 0 + (2 / 3 : ℝ) * s 1) = 1 := by
      simp [s, boundaryPoint, center, Matrix.vecHead, Matrix.vecTail]
      ring
    constructor
    · intro hsum
      have hrLower :
          (4 / 3 : ℝ) * r 0 + (2 / 3 : ℝ) * r 1 ≤ facetMax r :=
        le_max_right _ _
      have hsLower :
          (4 / 3 : ℝ) * s 0 + (2 / 3 : ℝ) * s 1 ≤ facetMax s :=
        le_max_right _ _
      have hrActive : facetMax r =
          (4 / 3 : ℝ) * r 0 + (2 / 3 : ℝ) * r 1 := by linarith
      have hsActive : facetMax s =
          (4 / 3 : ℝ) * s 0 + (2 / 3 : ℝ) * s 1 := by linarith
      rcases (facetMax_eq_right_iff r).1 hrActive with ⟨hr0, hr1⟩
      rcases (facetMax_eq_right_iff s).1 hsActive with ⟨hs0, hs1⟩
      simp [s, boundaryPoint, center, Matrix.vecHead, Matrix.vecTail] at hs0 hs1
      refine ⟨hr0, ?_, hr1, ?_⟩
      · linarith
      · linarith
    · rintro ⟨hr0, hr0', hr1, hr1'⟩
      have hrActive := (facetMax_eq_right_iff r).2 ⟨hr0, hr1⟩
      have hsActive : facetMax s =
          (4 / 3 : ℝ) * s 0 + (2 / 3 : ℝ) * s 1 := by
        apply (facetMax_eq_right_iff s).2
        constructor <;>
          simp [s, boundaryPoint, center, Matrix.vecHead, Matrix.vecTail] <;> linarith
      rw [hrActive, hsActive, hlinear]

/-- The union of the four boundary spindles, on which every minimal lifting of `cutGauge`
agrees with `cutGauge`. -/
@[expose] def liftingRegion : Set (Fin 2 → ℝ) :=
  {r : (Fin 2 → ℝ) | ∃ i : Fin 4, r ∈ spindle i}

/-- Membership in `liftingRegion` means membership in one of the four spindles
attached to the boundary lattice points of `K`. -/
theorem mem_liftingRegion_iff
    {r : Fin 2 → ℝ} :
    r ∈ liftingRegion ↔
      ∃ i : Fin 4, r ∈ spindle i :=
  Iff.rfl

/-- A minimal lifting agrees with the gauge at every point of a spindle. -/
lemma minimalLifting_eq_cutGauge_of_mem_spindle
    (π : (Fin 2 → ℝ) → ℝ)
    (hπ : IsMinimalLiftingOf center π cutGauge)
    {i : Fin 4} {r : Fin 2 → ℝ}
    (hr : r ∈ spindle i) :
    π r = cutGauge r := by
  have hupper : π r ≤ cutGauge r :=
    (minimal_lifting_le_trivial_lifting center cutGauge π hπ r).trans (by
      simpa using
        (trivial_lifting_le_translate (continuousValidFunctionNonnegative cutGauge_isContinuousValid)
          r (0 : Fin 2 → ℤ)))
  have hcast : (fun j ↦ ((boundaryIntegerPoint i) j : ℝ)) = boundaryPoint i :=
    cast_boundaryIntegerPoint i
  have htouch :
      cutGauge (fun j ↦ r j + ((0 : Fin 2 → ℤ) j : ℝ)) +
        cutGauge ((fun j ↦ ((boundaryIntegerPoint i) j : ℝ)) - center -
          (fun j ↦ r j + ((0 : Fin 2 → ℤ) j : ℝ))) = 1 := by
    simpa [hcast] using mem_spindle_iff.mp hr
  have hlower := hπ.toIsValidGomoryJohnsonPair.le_of_integerTranslate_touching
    r (0 : Fin 2 → ℤ) (boundaryIntegerPoint i) htouch
  exact le_antisymm hupper (by simpa using hlower)

/-- Membership in a spindle makes `cutGauge` minimal along every integer translate. -/
lemma cutGauge_le_translate_of_mem_liftingRegion
    {r : Fin 2 → ℝ} (hr : r ∈ liftingRegion) (w : Fin 2 → ℤ) :
    cutGauge r ≤ cutGauge (fun j ↦ r j + (w j : ℝ)) := by
  rcases (mem_liftingRegion_iff).1 hr with ⟨i, hi⟩
  let s : (Fin 2 → ℝ) := fun j ↦ r j + (w j : ℝ)
  let t : (Fin 2 → ℝ) := boundaryPoint i - center - r
  let z : (Fin 2 → ℤ) := fun j ↦ boundaryIntegerPoint i j + w j
  have hcast :
      (fun j ↦ ((boundaryIntegerPoint i) j : ℝ)) =
        boundaryPoint i := by
    simpa [Function.comp_def] using cast_boundaryIntegerPoint i
  have hsum : s + t = (fun j ↦ (z j : ℝ)) - center := by
    ext j
    have hcastj := congrFun hcast j
    simp [s, t, z, Pi.add_apply, Pi.sub_apply]
    rw [hcastj]
    ring
  have hone : 1 ≤ cutGauge (s + t) := by
    rw [hsum]
    exact one_le_cutGauge_sub_integerPoint z
  have hadd : cutGauge (s + t) ≤
      cutGauge s + cutGauge t :=
    cutGauge_add_le s t
  have htouch : cutGauge r + cutGauge t = 1 := hi
  -- The integer-point lower bound and subadditivity compare the translated value with `ψ r`.
  dsimp only [s] at hadd ⊢
  linarith

/-- Integer translates of the lifting region cover the whole plane. -/
theorem liftingRegion_covers
    (r : Fin 2 → ℝ) :
    ∃ w : (Fin 2 → ℤ), (fun i : Fin 2 ↦ r i + (w i : ℝ)) ∈ liftingRegion := by
  let m : ℤ := ⌊r 0⌋
  let n : ℤ := ⌊r 1⌋
  let a : ℝ := r 0 - (m : ℝ)
  let b : ℝ := r 1 - (n : ℝ)
  have ha0 : 0 ≤ a := by
    dsimp [a, m]
    exact sub_nonneg.mpr (Int.floor_le (r 0))
  have ha1 : a < 1 := by
    have h := Int.lt_floor_add_one (r 0)
    change r 0 < (m : ℝ) + 1 at h
    dsimp only [a]
    linarith
  have hb0 : 0 ≤ b := by
    dsimp [b, n]
    exact sub_nonneg.mpr (Int.floor_le (r 1))
  have hb1 : b < 1 := by
    have h := Int.lt_floor_add_one (r 1)
    change r 1 < (n : ℝ) + 1 at h
    dsimp only [b]
    linarith
  -- Place the fractional part in one of the four explicit spindle regions.
  by_cases haHalf : a ≤ (1 / 2 : ℝ)
  · by_cases habThreeHalves : a + 2 * b ≤ (3 / 2 : ℝ)
    · refine ⟨![-m, -n], ?_⟩
      rw [mem_liftingRegion_iff]
      refine ⟨3, ?_⟩
      rw [spindle_apply]
      simp only [spindle11, Set.mem_ofPred_eq]
      norm_num [a, b, m, n, Matrix.vecHead, Matrix.vecTail]
      refine ⟨?_, ?_, ?_, ?_⟩
      · linarith
      · linarith
      · linarith
      · linarith
    · by_cases habTwo : a + 2 * b ≤ 2
      · refine ⟨![-m, -n - 1], ?_⟩
        rw [mem_liftingRegion_iff]
        refine ⟨1, ?_⟩
        rw [spindle_apply]
        simp only [spindle10]
        norm_num [a, b, m, n, Matrix.vecHead, Matrix.vecTail]
        refine ⟨?_, ?_, ?_, ?_⟩
        · linarith
        · linarith
        · linarith
        · linarith
      · refine ⟨![-m, -n - 1], ?_⟩
        rw [mem_liftingRegion_iff]
        refine ⟨3, ?_⟩
        rw [spindle_apply]
        simp only [spindle11, Set.mem_ofPred_eq]
        norm_num [a, b, m, n, Matrix.vecHead, Matrix.vecTail]
        refine ⟨?_, ?_, ?_, ?_⟩
        · linarith
        · linarith
        · linarith
        · linarith
  · have haHalf' : (1 / 2 : ℝ) < a := lt_of_not_ge haHalf
    by_cases hbLow : 2 * b ≤ a + (1 / 2 : ℝ)
    · refine ⟨![-m - 1, -n], ?_⟩
      rw [mem_liftingRegion_iff]
      refine ⟨2, ?_⟩
      rw [spindle_apply]
      simp only [spindle01]
      norm_num [a, b, m, n, Matrix.vecHead, Matrix.vecTail]
      refine ⟨?_, ?_, ?_, ?_⟩
      · linarith
      · linarith
      · linarith
      · linarith
    · have hbLow' : a + (1 / 2 : ℝ) < 2 * b := lt_of_not_ge hbLow
      by_cases habTwo : a + 2 * b ≤ 2
      · refine ⟨![-m, -n - 1], ?_⟩
        rw [mem_liftingRegion_iff]
        refine ⟨1, ?_⟩
        rw [spindle_apply]
        simp only [spindle10]
        norm_num [a, b, m, n, Matrix.vecHead, Matrix.vecTail]
        refine ⟨?_, ?_, ?_, ?_⟩
        · linarith
        · linarith
        · linarith
        · linarith
      · have habTwo' : 2 < a + 2 * b := lt_of_not_ge habTwo
        by_cases hbMiddle : 2 * b ≤ a + 1
        · refine ⟨![-m - 1, -n - 1], ?_⟩
          rw [mem_liftingRegion_iff]
          refine ⟨0, ?_⟩
          rw [spindle_apply]
          simp only [spindle00]
          norm_num [a, b, m, n, Matrix.vecHead, Matrix.vecTail]
          refine ⟨?_, ?_, ?_, ?_⟩
          · linarith
          · linarith

          · linarith
          · linarith
        · have hbMiddle' : a + 1 < 2 * b := lt_of_not_ge hbMiddle
          refine ⟨![-m - 1, -n - 1], ?_⟩
          rw [mem_liftingRegion_iff]
          refine ⟨2, ?_⟩
          rw [spindle_apply]
          simp only [spindle01]
          norm_num [a, b, m, n, Matrix.vecHead, Matrix.vecTail]
          refine ⟨?_, ?_, ?_, ?_⟩
          · linarith
          · linarith
          · linarith
          · linarith

/-- The lifting region is exactly the set of integer-translate minimizers of `cutGauge`. -/
lemma mem_liftingRegion_iff_le_translates {r : Fin 2 → ℝ} :
    r ∈ liftingRegion ↔
      ∀ w : (Fin 2 → ℤ), cutGauge r ≤
        cutGauge (fun j ↦ r j + (w j : ℝ)) := by
  constructor
  · intro hr w
    exact cutGauge_le_translate_of_mem_liftingRegion hr w
  · intro hminimal
    obtain ⟨w, hw⟩ := liftingRegion_covers r
    let s : Fin 2 → ℝ := fun j ↦ r j + (w j : ℝ)
    have hsRegion : s ∈ liftingRegion := hw
    have hrLe : cutGauge r ≤ cutGauge s := hminimal w
    have hsLe : cutGauge s ≤ cutGauge r := by
      have h := cutGauge_le_translate_of_mem_liftingRegion hsRegion (fun j ↦ -w j)
      simpa [s] using h
    have heq : cutGauge r = cutGauge s := le_antisymm hrLe hsLe
    rcases (mem_liftingRegion_iff).1 hsRegion with ⟨i, hi⟩
    let z : (Fin 2 → ℤ) := fun j ↦ boundaryIntegerPoint i j - w j
    have hcast :
        (fun j ↦ ((boundaryIntegerPoint i) j : ℝ)) =
          boundaryPoint i := by
      simpa [Function.comp_def] using cast_boundaryIntegerPoint i
    have hcomplement :
        (fun j ↦ (z j : ℝ)) - center - r =
          boundaryPoint i - center - s := by
      ext j
      have hcastj := congrFun hcast j
      simp [z, s, Pi.sub_apply]
      rw [hcastj]
      ring
    have htouch :
        cutGauge r +
          cutGauge ((fun j ↦ (z j : ℝ)) - center - r) = 1 := by
      rw [heq, hcomplement]
      exact hi
    have hsum :
        r + ((fun j ↦ (z j : ℝ)) - center - r) =
          (fun j ↦ (z j : ℝ)) - center := by
      ext j
      simp [Pi.add_apply, Pi.sub_apply]
    have hpsiUpper :
        cutGauge ((fun j ↦ (z j : ℝ)) - center) ≤ 1 := by
      rw [← hsum]
      exact (cutGauge_add_le r _).trans_eq htouch
    obtain ⟨k, hk⟩ := integerPoint_eq_boundary_of_cutGauge_le_one z hpsiUpper
    rw [mem_liftingRegion_iff]
    refine ⟨k, ?_⟩
    change cutGauge r +
      cutGauge (boundaryPoint k - center - r) = 1
    rw [← hk]
    exact htouch

/-- If `π` is any minimal lifting of `cutGauge`, the set
`{r | π r = cutGauge r}` is the union of the four spindles attached to the boundary lattice
points `(0, 0)`, `(1, 0)`, `(0, 1)`, and `(1, 1)` of `K`. -/
theorem minimalLifting_agreementSet_eq_liftingRegion
    (π : (Fin 2 → ℝ) → ℝ)
    (hπ : IsMinimalLiftingOf center π cutGauge) :
    {r : (Fin 2 → ℝ) | π r = cutGauge r} = liftingRegion := by
  ext r
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hπr
    apply mem_liftingRegion_iff_le_translates.mpr
    intro w
    have hπUpper : π r ≤ trivial_lifting cutGauge r :=
      minimal_lifting_le_trivial_lifting center cutGauge π hπ r
    rw [← hπr]
    exact hπUpper.trans
      (trivial_lifting_le_translate (continuousValidFunctionNonnegative cutGauge_isContinuousValid)
        r w)
  · intro hr
    rcases (mem_liftingRegion_iff).1 hr with ⟨i, hi⟩
    -- On each spindle, mixed validity and the universal trivial-lifting bound give equality.
    exact minimalLifting_eq_cutGauge_of_mem_spindle π hπ hi

/-- Because the lifting region covers `ℝ²` modulo integer translations, the trivial lifting of
`cutGauge` is a minimal lifting of `cutGauge`. -/
instance instMinimalTrivialLifting :
    IsMinimalLiftingOf center (trivial_lifting cutGauge) cutGauge := by
  apply trivial_lifting_isMinimal_of_covering_touch center cutGauge cutGauge_isContinuousValid
  intro r
  obtain ⟨w, hw⟩ := liftingRegion_covers r
  obtain ⟨i, hi⟩ := mem_liftingRegion_iff.mp hw
  refine ⟨w, boundaryIntegerPoint i, ?_⟩
  have hcast : (fun j ↦ ((boundaryIntegerPoint i) j : ℝ)) = boundaryPoint i :=
    cast_boundaryIntegerPoint i
  rw [hcast]
  exact mem_spindle_iff.mp hi

/-- Every minimal lifting of `cutGauge` coincides with the trivial lifting of `cutGauge`, which is
therefore the unique minimal lifting at `center`. -/
theorem minimalLifting_eq_trivial
    {π : (Fin 2 → ℝ) → ℝ}
    (hπ : IsMinimalLiftingOf center π cutGauge) :
    π = trivial_lifting cutGauge := by
  -- Minimality of the trivial lifting turns the universal upper bound into equality.
  exact instMinimalTrivialLifting.eq_of_le
    hπ.toIsValidGomoryJohnsonPair
    (minimal_lifting_le_trivial_lifting center cutGauge π hπ)

/-- The function `cutGauge` has a unique minimal lifting. -/
theorem existsUnique_minimalLifting :
    ∃! π : (Fin 2 → ℝ) → ℝ, IsMinimalLiftingOf center π cutGauge := by
  -- The trivial lifting is minimal, and the preceding comparison proves uniqueness.
  refine ExistsUnique.intro (trivial_lifting cutGauge)
    instMinimalTrivialLifting ?_
  intro π hπ
  exact minimalLifting_eq_trivial hπ

end LatticeFreeTriangle.HalfIntegral
