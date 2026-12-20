/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import ReasLib.Analysis.Convex.SublinearGauge
public import ReasLib.Optimization.IntegerProgramming.ContinuousRelaxationGauge
public import ReasLib.Optimization.IntegerProgramming.LatticeTriangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gauge of the axis triangle

The axis triangle is defined by the two coordinate lower bounds and the bound
`x 0 + x 1 ≤ 2`. After translating an interior point to the origin, the
gauge is the maximum of the three normalized facet functionals. The module
identifies the directions on which each functional attains this maximum.

The gauge is minimal valid for the continuous infinite relaxation and equals
one on the displacements from the interior point to the three designated
boundary lattice points.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 6.3.4.
-/

open scoped Pointwise

noncomputable section

public section

namespace ReasLib.Optimization.IntegerProgramming.LatticeTriangle

/-- The axis triangle shifted by `-f`, written as `{r | r + f ∈ axisTriangle}`. -/
@[expose] def shiftedTriangle (f : Fin 2 → ℝ) : Set (Fin 2 → ℝ) :=
  {r : Fin 2 → ℝ | r + f ∈ axisTriangle}

/-- Translating the axis triangle by `-f` via pointwise addition gives `shiftedTriangle f`. -/
theorem shiftedTriangle_eq_neg_vadd
    (f : Fin 2 → ℝ) :
    shiftedTriangle f = (-f) +ᵥ axisTriangle := by
  calc
    shiftedTriangle f = (fun r : Fin 2 → ℝ ↦ f +ᵥ r) ⁻¹' axisTriangle := by
      ext r
      change r + f ∈ axisTriangle ↔ f + r ∈ axisTriangle
      rw [add_comm r f]
    _ = (-f) +ᵥ axisTriangle := Set.preimage_vadd f axisTriangle

/-- `shiftedTriangle f` is the translate of the triangle by `-f`, written by its
three facet inequalities. -/
theorem shiftedTriangle_eq_halfspaces
    (f : Fin 2 → ℝ) :
    shiftedTriangle f =
      {r : Fin 2 → ℝ |
        -(f 0) ≤ r 0 ∧
          -(f 1) ≤ r 1 ∧
            r 0 + r 1 ≤ (2 : ℝ) - (f 0 + f 1)} := by
  -- Translate each of the three facet inequalities coordinatewise.
  ext r
  rw [shiftedTriangle, axisTriangle_eq_halfspaces]
  simp only [Set.mem_ofPred_eq, Pi.add_apply]
  constructor
  · rintro ⟨h0, h1, hsum⟩
    refine ⟨?_, ?_, ?_⟩
    · linarith
    · linarith
    · linarith
  · rintro ⟨h0, h1, hsum⟩
    refine ⟨?_, ?_, ?_⟩
    · linarith
    · linarith
    · linarith

/-- The gauge of the axis triangle translated by `-f`. -/
@[expose] def cutGauge (f : Fin 2 → ℝ) : (Fin 2 → ℝ) → ℝ :=
  gauge (shiftedTriangle f)

/-- Unfolding `cutGauge f` recovers the gauge of `shiftedTriangle f`. -/
theorem cutGauge_def
    (f : Fin 2 → ℝ) :
    cutGauge f = gauge (shiftedTriangle f) :=
  rfl

/-- The normalized maximum of the three translated facet functionals. -/
@[expose] def facetMax (f r : Fin 2 → ℝ) : ℝ :=
  max (max (-r 0 / f 0) (-r 1 / f 1))
    ((r 0 + r 1) / (2 - (f 0 + f 1)))

/-- The normalized facet maximum is nonnegative when the center lies in the triangle interior. -/
lemma facetMax_nonnegative
    {f : Fin 2 → ℝ} (hf : f ∈ interior axisTriangle) (r : Fin 2 → ℝ) :
    0 ≤ facetMax f r := by
  rcases (mem_interior_axisTriangle_iff f).1 hf with ⟨hf0, hf1, hfsum⟩
  by_contra hnonneg
  have hmax : facetMax f r < 0 := lt_of_not_ge hnonneg
  have h0 : -r 0 / f 0 < 0 :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hmax
  have h1 : -r 1 / f 1 < 0 :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hmax
  have hsum : (r 0 + r 1) / (2 - (f 0 + f 1)) < 0 :=
    lt_of_le_of_lt (le_max_right _ _) hmax
  -- Positivity of the three denominators makes the three strict signs contradictory.
  have h0' : -r 0 < 0 := by
    simpa using (div_lt_iff₀ hf0).1 h0
  have h1' : -r 1 < 0 := by
    simpa using (div_lt_iff₀ hf1).1 h1
  have hdenom : 0 < 2 - (f 0 + f 1) := by
    linarith
  have hrsum : r 0 + r 1 < 0 := by
    simpa using (div_lt_iff₀ hdenom).1 hsum
  linarith

/-- The normalized facet maximum is subadditive. -/
private lemma facetMax_add_le (f r s : Fin 2 → ℝ) :
    facetMax f (r + s) ≤
      facetMax f r + facetMax f s := by
  have hr0 : -r 0 / f 0 ≤ facetMax f r :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have hr1 : -r 1 / f 1 ≤ facetMax f r :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have hrsum : (r 0 + r 1) / (2 - (f 0 + f 1)) ≤ facetMax f r :=
    le_max_right _ _
  have hs0 : -s 0 / f 0 ≤ facetMax f s :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have hs1 : -s 1 / f 1 ≤ facetMax f s :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have hssum : (s 0 + s 1) / (2 - (f 0 + f 1)) ≤ facetMax f s :=
    le_max_right _ _
  -- Bound each linear branch by the sum of its two pointwise maxima.
  unfold facetMax
  refine max_le (max_le ?_ ?_) ?_
  · calc
      -(r + s) 0 / f 0 = -r 0 / f 0 + -s 0 / f 0 := by
        simp only [Pi.add_apply]
        ring
      _ ≤ facetMax f r + facetMax f s := add_le_add hr0 hs0
  · calc
      -(r + s) 1 / f 1 = -r 1 / f 1 + -s 1 / f 1 := by
        simp only [Pi.add_apply]
        ring
      _ ≤ facetMax f r + facetMax f s := add_le_add hr1 hs1
  · calc
      ((r + s) 0 + (r + s) 1) / (2 - (f 0 + f 1)) =
          (r 0 + r 1) / (2 - (f 0 + f 1)) +
            (s 0 + s 1) / (2 - (f 0 + f 1)) := by
        simp only [Pi.add_apply]
        ring
      _ ≤ facetMax f r + facetMax f s :=
        add_le_add hrsum hssum

/-- Positive scalar multiplication commutes with the normalized facet maximum. -/
private lemma facetMax_smul
    (f r : Fin 2 → ℝ) (c : ℝ) (hc : 0 < c) :
    facetMax f (c • r) = c * facetMax f r := by
  have hbranch0 : -(c * r 0) / f 0 = c * (-r 0 / f 0) := by
    ring
  have hbranch1 : -(c * r 1) / f 1 = c * (-r 1 / f 1) := by
    ring
  have hbranchSum :
      (c * r 0 + c * r 1) / (2 - (f 0 + f 1)) =
        c * ((r 0 + r 1) / (2 - (f 0 + f 1))) := by
    ring
  -- Pull the nonnegative scalar through the two nested maxima.
  simp only [facetMax, Pi.smul_apply, smul_eq_mul,
    hbranch0, hbranch1, hbranchSum]
  rw [← mul_max_of_nonneg _ _ hc.le, ← mul_max_of_nonneg _ _ hc.le]

/-- The normalized facet maximum is sublinear. -/
lemma facetMax_sublinear (f : Fin 2 → ℝ) :
    (facetMax f).Sublinear := by
  -- Package subadditivity and positive homogeneity for the gauge reconstruction theorem.
  exact ⟨facetMax_add_le f, facetMax_smul f⟩

/-- The shifted triangle is the unit sublevel set of its normalized facet maximum. -/
lemma shiftedTriangle_eq_unitSublevel
    {f : Fin 2 → ℝ} (hf : f ∈ interior axisTriangle) :
    shiftedTriangle f =
      sublinear_unit_sublevel_set (facetMax f) := by
  rcases (mem_interior_axisTriangle_iff f).1 hf with ⟨hf0, hf1, hfsum⟩
  have hdenom : 0 < 2 - (f 0 + f 1) := by
    linarith
  rw [shiftedTriangle_eq_halfspaces]
  ext r
  simp only [Set.mem_ofPred_eq, sublinear_unit_sublevel_set, facetMax,
    max_le_iff]
  -- Clearing the three positive denominators recovers the translated facet inequalities.
  constructor
  · rintro ⟨h0, h1, hsum⟩
    have hneg0 : -r 0 ≤ f 0 := by
      linarith
    have hneg1 : -r 1 ≤ f 1 := by
      linarith
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact (div_le_one hf0).2 hneg0
    · exact (div_le_one hf1).2 hneg1
    · exact (div_le_one hdenom).2 hsum
  · rintro ⟨⟨h0, h1⟩, hsum⟩
    refine ⟨?_, ?_, ?_⟩
    · have := (div_le_one hf0).1 h0
      linarith
    · have := (div_le_one hf1).1 h1
      linarith
    · exact (div_le_one hdenom).1 hsum

/-- The gauge of the shifted triangle is its normalized three-facet maximum. -/
lemma cutGauge_apply
    {f : Fin 2 → ℝ} (hf : f ∈ interior axisTriangle) (r : Fin 2 → ℝ) :
    cutGauge f r = facetMax f r := by
  -- Use the unit-sublevel interface so later proofs never unfold the gauge construction.
  rw [cutGauge_def, shiftedTriangle_eq_unitSublevel hf]
  exact gauge_sublinear_unit_sublevel_set_eq
    (facetMax_sublinear f) (facetMax_nonnegative hf) r

/-- The first-coordinate facet is active exactly on its two comparison halfspaces. -/
lemma facetMax_eq_first_iff
    {f : Fin 2 → ℝ} (hf : f ∈ interior axisTriangle) (r : Fin 2 → ℝ) :
    facetMax f r = -r 0 / f 0 ↔
      f 1 * r 0 - f 0 * r 1 ≤ 0 ∧
        (2 - f 1) * r 0 + f 0 * r 1 ≤ 0 := by
  rcases (mem_interior_axisTriangle_iff f).1 hf with ⟨hf0, hf1, hfsum⟩
  have hc : 0 < 2 - (f 0 + f 1) := by
    linarith
  constructor
  · intro hactive
    have hsecond : -r 1 / f 1 ≤ -r 0 / f 0 := by
      calc
        -r 1 / f 1 ≤ facetMax f r :=
          le_trans (le_max_right _ _) (le_max_left _ _)
        _ = -r 0 / f 0 := hactive
    have hthird : (r 0 + r 1) / (2 - (f 0 + f 1)) ≤ -r 0 / f 0 := by
      calc
        (r 0 + r 1) / (2 - (f 0 + f 1)) ≤ facetMax f r :=
          le_max_right _ _
        _ = -r 0 / f 0 := hactive
    have hsecondCross := (div_le_div_iff₀ hf1 hf0).1 hsecond
    have hthirdCross := (div_le_div_iff₀ hc hf0).1 hthird
    constructor
    · nlinarith
    · nlinarith
  · rintro ⟨hsecond, hthird⟩
    have hsecond' : -r 1 / f 1 ≤ -r 0 / f 0 := by
      apply (div_le_div_iff₀ hf1 hf0).2
      nlinarith
    have hthird' : (r 0 + r 1) / (2 - (f 0 + f 1)) ≤ -r 0 / f 0 := by
      apply (div_le_div_iff₀ hc hf0).2
      nlinarith
    unfold facetMax
    rw [max_eq_left hsecond', max_eq_left hthird']

/-- The second-coordinate facet is active exactly on its two comparison halfspaces. -/
lemma facetMax_eq_second_iff
    {f : Fin 2 → ℝ} (hf : f ∈ interior axisTriangle) (r : Fin 2 → ℝ) :
    facetMax f r = -r 1 / f 1 ↔
      0 ≤ f 1 * r 0 - f 0 * r 1 ∧
        f 1 * r 0 + (2 - f 0) * r 1 ≤ 0 := by
  rcases (mem_interior_axisTriangle_iff f).1 hf with ⟨hf0, hf1, hfsum⟩
  have hc : 0 < 2 - (f 0 + f 1) := by
    linarith
  constructor
  · intro hactive
    have hfirst : -r 0 / f 0 ≤ -r 1 / f 1 := by
      calc
        -r 0 / f 0 ≤ facetMax f r :=
          le_trans (le_max_left _ _) (le_max_left _ _)
        _ = -r 1 / f 1 := hactive
    have hthird : (r 0 + r 1) / (2 - (f 0 + f 1)) ≤ -r 1 / f 1 := by
      calc
        (r 0 + r 1) / (2 - (f 0 + f 1)) ≤ facetMax f r :=
          le_max_right _ _
        _ = -r 1 / f 1 := hactive
    have hfirstCross := (div_le_div_iff₀ hf0 hf1).1 hfirst
    have hthirdCross := (div_le_div_iff₀ hc hf1).1 hthird
    constructor
    · nlinarith
    · nlinarith
  · rintro ⟨hfirst, hthird⟩
    have hfirst' : -r 0 / f 0 ≤ -r 1 / f 1 := by
      apply (div_le_div_iff₀ hf0 hf1).2
      nlinarith
    have hthird' : (r 0 + r 1) / (2 - (f 0 + f 1)) ≤ -r 1 / f 1 := by
      apply (div_le_div_iff₀ hc hf1).2
      nlinarith
    unfold facetMax
    rw [max_eq_right hfirst', max_eq_left hthird']

/-- The diagonal facet is active exactly on its two comparison halfspaces. -/
lemma facetMax_eq_diagonal_iff
    {f : Fin 2 → ℝ} (hf : f ∈ interior axisTriangle) (r : Fin 2 → ℝ) :
    facetMax f r = (r 0 + r 1) / (2 - (f 0 + f 1)) ↔
      0 ≤ f 1 * r 0 + (2 - f 0) * r 1 ∧
        0 ≤ (2 - f 1) * r 0 + f 0 * r 1 := by
  rcases (mem_interior_axisTriangle_iff f).1 hf with ⟨hf0, hf1, hfsum⟩
  have hc : 0 < 2 - (f 0 + f 1) := by
    linarith
  constructor
  · intro hactive
    have hfirst : -r 0 / f 0 ≤ (r 0 + r 1) / (2 - (f 0 + f 1)) := by
      calc
        -r 0 / f 0 ≤ facetMax f r :=
          le_trans (le_max_left _ _) (le_max_left _ _)
        _ = (r 0 + r 1) / (2 - (f 0 + f 1)) := hactive
    have hsecond : -r 1 / f 1 ≤ (r 0 + r 1) / (2 - (f 0 + f 1)) := by
      calc
        -r 1 / f 1 ≤ facetMax f r :=
          le_trans (le_max_right _ _) (le_max_left _ _)
        _ = (r 0 + r 1) / (2 - (f 0 + f 1)) := hactive
    have hfirstCross := (div_le_div_iff₀ hf0 hc).1 hfirst
    have hsecondCross := (div_le_div_iff₀ hf1 hc).1 hsecond
    constructor
    · nlinarith
    · nlinarith
  · rintro ⟨hsecond, hfirst⟩
    have hfirst' : -r 0 / f 0 ≤ (r 0 + r 1) / (2 - (f 0 + f 1)) := by
      apply (div_le_div_iff₀ hf0 hc).2
      nlinarith
    have hsecond' : -r 1 / f 1 ≤ (r 0 + r 1) / (2 - (f 0 + f 1)) := by
      apply (div_le_div_iff₀ hf1 hc).2
      nlinarith
    unfold facetMax
    rw [max_eq_right (max_le hfirst' hsecond')]

/-- If `f` lies in the interior of the maximal lattice-free triangle `B`, then
the gauge `ψ` of `B - f` is a minimal valid function for `R_f`. -/
theorem cutGauge_isMinimalValid
    {f : Fin 2 → ℝ}
    (hf : f ∈ interior axisTriangle) :
    IsMinimalValidFunctionForContinuousInfiniteRelaxation f (cutGauge f) := by
  -- Apply the general maximal-lattice-free gauge theorem and align the addition convention.
  simpa [cutGauge, shiftedTriangle, add_comm] using
    gaugeTranslateIsMinimalOfMaximalLatticeFree
      axisTriangle_is_maximal_lattice_free hf

/-- At an interior center, the gauge of the shifted axis triangle is a minimal valid
function for the continuous infinite relaxation. -/
instance instCutGaugeIsMinimalValid
    {f : Fin 2 → ℝ} [Fact (f ∈ interior axisTriangle)] :
    IsMinimalValidFunctionForContinuousInfiniteRelaxation f (cutGauge f) :=
  cutGauge_isMinimalValid ‹Fact (f ∈ interior axisTriangle)›.out

/-- For each of the three boundary lattice points `z_i`, the gauge of `B - f`
evaluated at `z_i - f` is equal to `1`. -/
theorem cutGauge_boundaryPoint_sub_eq_one
    {f : Fin 2 → ℝ}
    (hf : f ∈ interior axisTriangle)
    (i : Fin 3) :
    cutGauge f (boundaryPoint i - f) = 1 := by
  have hmem :
      boundaryPoint i - f ∈ shiftedTriangle f := by
    -- Adding `f` back recovers the boundary point of the original triangle.
    simpa [shiftedTriangle, sub_eq_add_neg, add_assoc] using
      boundaryPoint_mem_axisTriangle i
  have hupper :
      cutGauge f (boundaryPoint i - f) ≤ 1 := by
    exact gauge_le_one_of_mem hmem
  have hz : (Int.cast ∘ boundaryIntegerPoint i : Fin 2 → ℝ) ∈ integerVectors 2 :=
    (mem_integerVectors_iff).2 ⟨boundaryIntegerPoint i, rfl⟩
  have hlower :
      1 ≤ cutGauge f
        ((Int.cast ∘ boundaryIntegerPoint i : Fin 2 → ℝ) - f) := by
    -- Lattice-freeness forces gauge at every translated integer point to be at least one.
    simpa [cutGauge, axisTriangle, shiftedTriangle, add_comm] using
      one_le_gauge_sub_of_integerPoint
        (convex_convexHull ℝ _) axisTriangle_is_lattice_free hf hz
  rw [cast_boundaryIntegerPoint] at hlower
  exact le_antisymm hupper hlower

end ReasLib.Optimization.IntegerProgramming.LatticeTriangle
