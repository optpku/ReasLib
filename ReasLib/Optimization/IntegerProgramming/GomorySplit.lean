/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.GomoryMixedInteger
public import ReasLib.Optimization.IntegerProgramming.IntersectionCut
import ReasLib.Optimization.IntegerProgramming.SplitRay
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Split intersection cuts from tableau rows

A tableau row with fractional right-hand side determines a split slab and rays
from the basic point along the nonbasic coordinates. The intersection coefficients
are the reciprocals of the ray exit parameters. When the basic row coefficient
is zero, these coefficients agree with the normalized Gomory mixed-integer
coefficients on the nonbasic coordinates, giving equality of the two cuts.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 6.2.
-/

open scoped BigOperators

public section

noncomputable section

namespace ReasLib.Optimization.IntegerProgramming.GomorySplit

open IntersectionCut

variable {n p : ℕ}

/-- The integral normal of the split for a tableau row `x_i = b - ∑ j, a j * x j`. Its basic
coordinate is one. Other integer coordinates are rounded down when their fractional part
is at most `Int.fract b` and up otherwise, and continuous coordinates are zero. In the
tableau interpretation, `a` is extended by zero outside the nonbasic indices. -/
@[expose] def normal
    (hpn : p ≤ n)
    (a : Fin n → ℝ)
    (i : Fin p)
    (b : ℝ) : Fin n → ℤ :=
  fun j ↦
    if j = Fin.castLE hpn i then
      1
    else if j.1 < p then
      if Int.fract (a j) ≤ Int.fract b then
        Int.floor (a j)
      else
        Int.ceil (a j)
    else
      0

/-- The coordinate formula for the tableau split normal, with the basic coordinate taking
priority over rounding on the integer prefix. -/
theorem normal_apply
    (hpn : p ≤ n)
    (a : Fin n → ℝ)
    (i : Fin p)
    (b : ℝ)
    (j : Fin n) :
    normal hpn a i b j =
      if j = Fin.castLE hpn i then
        1
      else if j.1 < p then
        if Int.fract (a j) ≤ Int.fract b then
          Int.floor (a j)
        else
          Int.ceil (a j)
      else
        0 :=
  rfl

/-- The closed tableau split slab `{x | π₀ ≤ πx ≤ π₀ + 1}`, with threshold `π₀ = ⌊b⌋`
and integral normal `π` determined by the row. -/
@[expose] def slab
    (hpn : p ≤ n)
    (a : Fin n → ℝ)
    (i : Fin p)
    (b : ℝ) : Set (Fin n → ℝ) :=
  {x |
    (Int.floor b : ℝ) ≤
        ∑ h : Fin n, (normal hpn a i b h : ℝ) * x h ∧
      (∑ h : Fin n, (normal hpn a i b h : ℝ) * x h) ≤
        (Int.floor b : ℝ) + 1}

/-- Membership in the tableau split slab means that the scalar product with its normal lies
between `⌊b⌋` and `⌊b⌋ + 1`, inclusive. -/
theorem mem_slab_iff
    (hpn : p ≤ n)
    (a : Fin n → ℝ)
    (i : Fin p)
    (b : ℝ)
    (x : Fin n → ℝ) :
    x ∈ slab hpn a i b ↔
      (Int.floor b : ℝ) ≤
          ∑ h : Fin n, (normal hpn a i b h : ℝ) * x h ∧
        (∑ h : Fin n, (normal hpn a i b h : ℝ) * x h) ≤
          (Int.floor b : ℝ) + 1 :=
  Iff.rfl

/-- The apex of the tableau rays has value `b` at the distinguished basic coordinate and
zero elsewhere. -/
@[expose] def apex
    (hpn : p ≤ n)
    (i : Fin p)
    (b : ℝ) : Fin n → ℝ :=
  fun h ↦
    if h = Fin.castLE hpn i then
      b
    else
      0

/-- The tableau apex has value `b` at the distinguished basic coordinate and zero elsewhere. -/
theorem apex_apply
    (hpn : p ≤ n)
    (i : Fin p)
    (b : ℝ)
    (h : Fin n) :
    apex hpn i b h =
      if h = Fin.castLE hpn i then
        b
      else
        0 :=
  rfl

/-- The tableau ray indexed by `j` has unit coordinate `j`, basic coordinate `-a j` when
distinct from `j`, and zero elsewhere. -/
@[expose] def ray
    (hpn : p ≤ n)
    (a : Fin n → ℝ)
    (i : Fin p)
    (j : Fin n) : Fin n → ℝ :=
  fun h ↦
    if h = j then
      1
    else if h = Fin.castLE hpn i then
      -a j
    else
      0

/-- A tableau ray has value one at its ray index, `-a j` at the distinct basic coordinate,
and zero at all other coordinates. -/
theorem ray_apply
    (hpn : p ≤ n)
    (a : Fin n → ℝ)
    (i : Fin p)
    (j h : Fin n) :
    ray hpn a i j h =
      if h = j then
        1
      else if h = Fin.castLE hpn i then
        -a j
      else
        0 :=
  rfl

/-- The subtype of ambient indices other than the distinguished basic coordinate of the row. -/
abbrev NonbasicIndex
    (hpn : p ≤ n)
    (i : Fin p) :=
  {j : Fin n // j ≠ Fin.castLE hpn i}

/-- The scalar product `π r^j` of the tableau split normal and the ray indexed by `j`. -/
@[expose] def directionValue
    (hpn : p ≤ n)
    (a : Fin n → ℝ)
    (i : Fin p)
    (b : ℝ)
    (j : Fin n) : ℝ :=
  ∑ h : Fin n, (normal hpn a i b h : ℝ) * ray hpn a i j h

/-- The supremum in the extended nonnegative reals of the admissible ray lengths from the
tableau apex in the closed split slab. -/
@[expose] def rayParameter
    (hpn : p ≤ n)
    (a : Fin n → ℝ)
    (i : Fin p)
    (b : ℝ)
    (j : Fin n) : ENNReal :=
  ray_intersection_parameter
    (slab hpn a i b)
    (apex hpn i b)
    (ray hpn a i)
    j

/-- The split intersection coefficient `1 / αⱼ` for a tableau ray, with coefficient zero
when the ray parameter is infinite. -/
@[expose] def intersectionCoefficient
    (hpn : p ≤ n)
    (a : Fin n → ℝ)
    (i : Fin p)
    (b : ℝ)
    (j : Fin n) : ℝ :=
  intersection_cut_coeff
    (slab hpn a i b)
    (apex hpn i b)
    (ray hpn a i)
    j

/-- The intersection cut of the tableau split slab, formed by summing its geometric weights
times the coordinates over the nonbasic indices and requiring a sum of at least one. -/
@[expose] def intersectionCut
    (hpn : p ≤ n)
    (a : Fin n → ℝ)
    (i : Fin p)
    (b : ℝ) : Set (Fin n → ℝ) :=
  {x |
    1 ≤ ∑ j : NonbasicIndex hpn i,
      intersectionCoefficient hpn a i b j * x j}

/-- Membership in the tableau split intersection cut is the normalized inequality over the
nonbasic indices with the split intersection coefficients as weights. -/
theorem mem_intersectionCut_iff
    (hpn : p ≤ n)
    (a : Fin n → ℝ)
    (i : Fin p)
    (b : ℝ)
    (x : Fin n → ℝ) :
    x ∈ intersectionCut hpn a i b ↔
      1 ≤ ∑ j : NonbasicIndex hpn i,
        intersectionCoefficient hpn a i b j * x j :=
  Iff.rfl

/-- On a nonbasic ray the split normal evaluates to the rounded integer coefficient minus
the row coefficient on the integer prefix, and to the negated row coefficient elsewhere. -/
theorem directionValue_eq_piecewise
    (hpn : p ≤ n)
    (a : Fin n → ℝ)
    (i : Fin p)
    (b : ℝ)
    (j : Fin n)
    (hj : j ≠ Fin.castLE hpn i) :
    directionValue hpn a i b j =
      if j.1 < p then
        if Int.fract (a j) ≤ Int.fract b then
          -Int.fract (a j)
        else
          1 - Int.fract (a j)
      else
        -a j := by
  classical
  -- Isolate the ray's unit coordinate and its distinguished basic coordinate in the sum.
  rw [directionValue]
  have hj_mem : j ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ j
  have hbasic_mem :
      Fin.castLE hpn i ∈ (Finset.univ.erase j : Finset (Fin n)) := by
    simp [hj.symm]
  rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem hj_mem,
    Finset.sdiff_singleton_eq_erase,
    Finset.sum_eq_add_sum_sdiff_singleton_of_mem hbasic_mem,
    Finset.sdiff_singleton_eq_erase]
  have hrest :
      ∑ h ∈ (Finset.univ.erase j).erase (Fin.castLE hpn i),
          (normal hpn a i b h : ℝ) *
            ray hpn a i j h = 0 := by
    apply Finset.sum_eq_zero
    intro h hh
    have hh_basic : h ≠ Fin.castLE hpn i := (Finset.mem_erase.mp hh).1
    have hh_j : h ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hh).2).1
    simp [ray, hh_j, hh_basic]
  rw [hrest, add_zero]
  have hray_j : ray hpn a i j j = 1 := by
    simp [ray]
  have hnormal_basic :
      normal hpn a i b (Fin.castLE hpn i) = 1 := by
    simp [normal]
  have hray_basic :
      ray hpn a i j (Fin.castLE hpn i) = -a j := by
    simp [ray, hj.symm]
  rw [hray_j, hnormal_basic, hray_basic, mul_one, Int.cast_one, one_mul]
  by_cases hlt : j.1 < p
  · by_cases hle : Int.fract (a j) ≤ Int.fract b
    · have hnormal_j :
          normal hpn a i b j = Int.floor (a j) := by
        simp [normal, hj, hlt, hle]
      rw [hnormal_j, ite_eq_left hlt, ite_eq_left hle]
      linarith [Int.floor_add_fract (a j)]
    · have hfract_ne : Int.fract (a j) ≠ 0 := by
        intro hzero
        apply hle
        simpa [hzero] using Int.fract_nonneg b
      have hnotint : a j ∉ Set.range (Int.cast : ℤ → ℝ) :=
        (Int.fract_ne_zero_iff).1 hfract_ne
      have hceil : Int.ceil (a j) = Int.floor (a j) + 1 :=
        (Int.ceil_eq_floor_add_one_iff_notMem _).2 hnotint
      have hnormal_j :
          normal hpn a i b j = Int.ceil (a j) := by
        simp [normal, hj, hlt, hle]
      rw [hnormal_j, ite_eq_left hlt, ite_eq_right hle]
      rw [hceil, Int.cast_add, Int.cast_one]
      linarith [Int.floor_add_fract (a j)]
  · have hnormal_j : normal hpn a i b j = 0 := by
      simp [normal, hj, hlt]
    rw [hnormal_j, Int.cast_zero, zero_add, ite_eq_right hlt]

/-- Along a tableau ray, the split normal has affine value `b + t * π r^j`. -/
private theorem normalEval_add_smul
    (hpn : p ≤ n)
    (a : Fin n → ℝ)
    (i : Fin p)
    (b : ℝ)
    (j : Fin n)
    (t : ℝ) :
    (∑ h : Fin n,
        (normal hpn a i b h : ℝ) *
          (apex hpn i b h + t * ray hpn a i j h)) =
      b + t * directionValue hpn a i b j := by
  classical
  -- Split the affine expression into its vertex and ray contributions.
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib]
  have hvertex :
      ∑ h : Fin n,
          (normal hpn a i b h : ℝ) *
            apex hpn i b h = b := by
    rw [Finset.sum_eq_single (Fin.castLE hpn i)]
    · simp [normal, apex]
    · intro h _ hh
      simp [apex, hh]
    · simp
  have hray :
      ∑ h : Fin n,
          (normal hpn a i b h : ℝ) *
            (t * ray hpn a i j h) =
        t * directionValue hpn a i b j := by
    calc
      ∑ h : Fin n,
          (normal hpn a i b h : ℝ) *
            (t * ray hpn a i j h) =
          ∑ h : Fin n, t *
            ((normal hpn a i b h : ℝ) *
              ray hpn a i j h) := by
            apply Finset.sum_congr rfl
            intro h _
            ring
      _ = t * (∑ h : Fin n,
          (normal hpn a i b h : ℝ) *
            ray hpn a i j h) := by
        rw [Finset.mul_sum]
      _ = t * directionValue hpn a i b j := rfl
  -- Substitute the two computed contributions into the split sum.
  rw [hvertex, hray]

/-- For a fractional right-hand side, the admissible nonnegative lengths along a tableau ray
form the closed interval up to the first slab boundary, or the entire nonnegative real
ray when the split-normal slope vanishes. -/
theorem rayAdmissibleParameters_eq_piecewise
    (hpn : p ≤ n)
    (a : Fin n → ℝ)
    (i : Fin p)
    (b : ℝ)
    (hfrac : Int.fract b ∈ Set.Ioo (0 : ℝ) 1)
    (j : Fin n) :
    ray_admissible_parameters
        (slab hpn a i b)
        (apex hpn i b)
        (ray hpn a i)
        j =
      if directionValue hpn a i b j < 0 then
        Set.Icc 0
          (Int.fract b /
            (-directionValue hpn a i b j))
      else if 0 < directionValue hpn a i b j then
        Set.Icc 0
          ((1 - Int.fract b) /
            directionValue hpn a i b j)
      else
        Set.Ici 0 := by
  -- First replace the interval description by its normalized affine form.
  rw [← nonnegativeAffineUnitIntervalParameters_eq_piecewise
    (Int.fract b)
    (directionValue hpn a i b j)
    hfrac]
  ext t
  rw [mem_ray_admissible_parameters_iff, Set.mem_ofPred_eq,
    mem_slab_iff]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [normalEval_add_smul]
  -- Subtracting `floor b` turns the split inequalities into the unit-interval inequalities.
  have hb : (Int.floor b : ℝ) + Int.fract b = b := by
    exact Int.floor_add_fract b
  constructor
  · rintro ⟨ht0, hlower, hupper⟩
    exact ⟨ht0, by linarith, by linarith⟩
  · rintro ⟨ht0, hlower, hupper⟩
    exact ⟨ht0, by linarith, by linarith⟩

/-- For a fractional right-hand side, the tableau ray exit parameter is the gap in the normal
value to the lower slab boundary for negative slope or the upper boundary for positive slope,
divided by the absolute slope. It is infinite when the slope is zero. -/
theorem rayParameter_eq_piecewise
    (hpn : p ≤ n)
    (a : Fin n → ℝ)
    (i : Fin p)
    (b : ℝ)
    (hfrac : Int.fract b ∈ Set.Ioo (0 : ℝ) 1)
    (j : Fin n) :
    ray_intersection_parameter
        (slab hpn a i b)
        (apex hpn i b)
        (ray hpn a i)
        j =
      if directionValue hpn a i b j < 0 then
        ENNReal.ofReal
          (Int.fract b /
            (-directionValue hpn a i b j))
      else if 0 < directionValue hpn a i b j then
        ENNReal.ofReal
          ((1 - Int.fract b) /
            directionValue hpn a i b j)
      else
        ⊤ := by
  -- Rewrite the supremum through the explicit admissible-parameter intervals.
  rw [ray_intersection_parameter_def,
    rayAdmissibleParameters_eq_piecewise hpn a i b hfrac j]
  by_cases hneg : directionValue hpn a i b j < 0
  · simpa [hneg] using ENNReal.sSup_ofReal_image_Icc_zero
      (div_nonneg hfrac.1.le (neg_nonneg.mpr hneg.le))
  · by_cases hpos : 0 < directionValue hpn a i b j
    · simpa [hneg, hpos] using ENNReal.sSup_ofReal_image_Icc_zero
        (div_nonneg (sub_nonneg.mpr hfrac.2.le) hpos.le)
    · simpa [hneg, hpos] using ENNReal.sSup_ofReal_image_Ici_zero

/-- For a fractional tableau right-hand side and a zero basic row coefficient, the split
intersection coefficient equals the Gomory mixed-integer coefficient on each nonbasic index. -/
theorem intersectionCoefficient_eq_prefixGomoryCoefficient
    (hpn : p ≤ n)
    (a : Fin n → ℝ)
    (i : Fin p)
    (b : ℝ)
    (hfrac : 0 < Int.fract b ∧ Int.fract b < 1)
    (ha_basic : a (Fin.castLE hpn i) = 0)
    (j : NonbasicIndex hpn i) :
    intersectionCoefficient hpn a i b j =
      prefixGomoryCoefficient p a b hfrac.1 j := by
  classical
  -- Convert the geometric ray supremum into its normalized slope coefficient.
  rw [intersectionCoefficient,
    intersection_cut_coeff_eq_inv_ray_intersection_parameter,
    rayParameter_eq_piecewise hpn a i b hfrac j,
    inv_piecewiseRayParameter
      (Int.fract b)
      (directionValue hpn a i b j)
      hfrac]
  -- Expand both the split slope and the algebraic mixed-integer coefficient by index type.
  rw [prefixGomoryCoefficient,
    gomory_mixed_integer_inequality_coefficient_eq,
    directionValue_eq_piecewise hpn a i b j j.property]
  by_cases hj_int : j.1.1 < p
  · have hj_mem : j.1 ∈ Finset.univ.filter (fun h : Fin n ↦ h.1 < p) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_int⟩
    simp only [ite_eq_left hj_mem, ite_eq_left hj_int]
    by_cases hle : Int.fract (a j) ≤ Int.fract b
    · simp only [ite_eq_left hle]
      by_cases hzero : Int.fract (a j) = 0
      · simp [hzero]
      · have hfract_pos : 0 < Int.fract (a j) :=
          lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hzero)
        simp [hfract_pos]
    · have hdirection_pos : 0 < 1 - Int.fract (a j) :=
        sub_pos.mpr (Int.fract_lt_one _)
      have hnot_gt : ¬1 < Int.fract (a j) :=
        not_lt_of_ge (Int.fract_lt_one _).le
      simp [hle, hdirection_pos, hnot_gt]
  · have hj_notmem : j.1 ∉ Finset.univ.filter (fun h : Fin n ↦ h.1 < p) := by
      intro hj_mem
      exact hj_int (Finset.mem_filter.mp hj_mem).2
    simp only [ite_eq_right hj_notmem, ite_eq_right hj_int]
    by_cases ha_nonneg : 0 ≤ a j
    · by_cases ha_zero : a j = 0
      · simp [ha_zero]
      · have ha_pos : 0 < a j := lt_of_le_of_ne ha_nonneg (Ne.symm ha_zero)
        simp [ha_nonneg, ha_pos]
    · have ha_neg : a j < 0 := lt_of_not_ge ha_nonneg
      have ha_not_pos : ¬0 < a j := not_lt_of_ge ha_neg.le
      simp [ha_nonneg, ha_neg, ha_not_pos]

/-- For a fractional tableau right-hand side and a zero basic row coefficient, the split
intersection cut equals the Gomory mixed-integer cut for the same row and integer prefix. -/
theorem intersectionCut_eq_prefixGomoryCut
    (hpn : p ≤ n)
    (a : Fin n → ℝ)
    (i : Fin p)
    (b : ℝ)
    (hfrac : 0 < Int.fract b ∧ Int.fract b < 1)
    (ha_basic : a (Fin.castLE hpn i) = 0) :
    intersectionCut hpn a i b =
      prefixGomoryCut p a b hfrac.1 := by
  classical
  ext x
  rw [mem_intersectionCut_iff,
    mem_prefixGomoryCut_iff]
  -- On the nonbasic subtype, the geometric coefficients agree term by term with Gomory's.
  have hrestricted :
      (∑ j : NonbasicIndex hpn i,
          intersectionCoefficient hpn a i b j * x j) =
        ∑ j : NonbasicIndex hpn i,
          prefixGomoryCoefficient p a b hfrac.1 j * x j := by
    apply Finset.sum_congr rfl
    intro j _
    rw [intersectionCoefficient_eq_prefixGomoryCoefficient
      hpn a i b hfrac ha_basic j]
  have hbasic_coeff :
      prefixGomoryCoefficient p a b hfrac.1 (Fin.castLE hpn i) = 0 := by
    rw [prefixGomoryCoefficient,
      gomory_mixed_integer_inequality_coefficient_eq]
    simp [ha_basic]
  -- The omitted basic summand is zero, so the restricted and full Gomory sums coincide.
  have hfull :
      (∑ j : Fin n, prefixGomoryCoefficient p a b hfrac.1 j * x j) =
        ∑ j : NonbasicIndex hpn i,
          prefixGomoryCoefficient p a b hfrac.1 j * x j := by
    simpa [NonbasicIndex, hbasic_coeff] using
      (Fintype.sum_eq_add_sum_subtype_ne
        (f := fun j : Fin n ↦
          prefixGomoryCoefficient p a b hfrac.1 j * x j)
        (Fin.castLE hpn i))
  rw [hrestricted, ← hfull]

end ReasLib.Optimization.IntegerProgramming.GomorySplit
