/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.NormNum

/-!
# Rational interval enclosures

A pair of rational endpoints encloses a real number when it lies between their
real casts. The enclosure rules cover sums, differences, negation, products,
and rational scaling. Products take the minimum and maximum of the four
endpoint products, and sums can be taken over lists or finite sets.

A decidable test compares the squares of proposed square-root endpoints
with the input interval's endpoints. The soundness lemma turns a successful
test into an enclosure of the square root of every enclosed real value.
-/

@[expose] public section

/-- A rational enclosure of a real quantity. Endpoint inequalities are separate
proof obligations, so no unchecked rounding operation enters a theorem. -/
abbrev RatInterval := ℚ × ℚ

namespace RatInterval

/-- Form a rational interval from its lower and upper endpoints. -/
abbrev mk (lower upper : ℚ) : RatInterval := Prod.mk lower upper

/-- The lower rational endpoint of an interval. -/
abbrev lower (I : RatInterval) : ℚ := Prod.fst I

/-- The upper rational endpoint of an interval. -/
abbrev upper (I : RatInterval) : ℚ := Prod.snd I

/-- A real number is enclosed when it lies between the two endpoints, inclusively. -/
def Contains (I : RatInterval) (x : ℝ) : Prop :=
  (I.lower : ℝ) ≤ x ∧ x ≤ (I.upper : ℝ)

/-- The interval whose two endpoints equal the given rational number. -/
def point (q : ℚ) : RatInterval := ⟨q, q⟩
/-- Add the lower endpoints and the upper endpoints separately. -/
def add (I J : RatInterval) : RatInterval := ⟨I.lower + J.lower, I.upper + J.upper⟩
/-- Negate and exchange the endpoints. -/
def neg (I : RatInterval) : RatInterval := ⟨-I.upper, -I.lower⟩
/-- Subtract an interval by adding its negation. -/
def sub (I J : RatInterval) : RatInterval := I.add J.neg
/-- Enclose products using the minimum and maximum of the four endpoint products. -/
def mul (I J : RatInterval) : RatInterval :=
  ⟨min (min (I.lower * J.lower) (I.lower * J.upper))
      (min (I.upper * J.lower) (I.upper * J.upper)),
    max (max (I.lower * J.lower) (I.lower * J.upper))
      (max (I.upper * J.lower) (I.upper * J.upper))⟩
/-- Scale an interval by multiplying it by the point interval of a rational scalar. -/
def scale (q : ℚ) (I : RatInterval) : RatInterval := (point q).mul I
/-- Scale an interval by one half. -/
def half (I : RatInterval) : RatInterval := scale (1 / 2) I

/-- A rational point interval encloses the real cast of that point. -/
@[simp] theorem contains_point (q : ℚ) : (point q).Contains (q : ℝ) := ⟨le_rfl, le_rfl⟩

/-- The sum of two enclosed real numbers lies in the sum of their intervals. -/
theorem Contains.add {I J : RatInterval} {x y : ℝ}
    (hx : I.Contains x) (hy : J.Contains y) : (I.add J).Contains (x + y) := by
  change ((I.lower + J.lower : ℚ) : ℝ) ≤ x + y ∧
    x + y ≤ ((I.upper + J.upper : ℚ) : ℝ)
  constructor <;> push_cast
  · exact add_le_add hx.1 hy.1
  · exact add_le_add hx.2 hy.2

/-- The negative of an enclosed real number lies in the negated interval. -/
theorem Contains.neg {I : RatInterval} {x : ℝ}
    (hx : I.Contains x) : I.neg.Contains (-x) := by
  change ((-I.upper : ℚ) : ℝ) ≤ -x ∧ -x ≤ ((-I.lower : ℚ) : ℝ)
  constructor <;> push_cast
  · exact neg_le_neg hx.2
  · exact neg_le_neg hx.1

/-- The difference of two enclosed real numbers lies in the difference of their intervals. -/
theorem Contains.sub {I J : RatInterval} {x y : ℝ}
    (hx : I.Contains x) (hy : J.Contains y) : (I.sub J).Contains (x - y) := by
  simpa only [RatInterval.sub, sub_eq_add_neg] using hx.add hy.neg

/-- The minimum and maximum of the four corner products bound the product of any
point in a rectangle with arbitrary real endpoints. -/
private theorem product_bounds {a b c d x y : ℝ}
    (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    min (min (a*c) (a*d)) (min (b*c) (b*d)) ≤ x*y ∧
      x*y ≤ max (max (a*c) (a*d)) (max (b*c) (b*d)) := by
  have lac : min (min (a*c) (a*d)) (min (b*c) (b*d)) ≤ a*c :=
    (min_le_left _ _).trans (min_le_left _ _)
  have lad : min (min (a*c) (a*d)) (min (b*c) (b*d)) ≤ a*d :=
    (min_le_left _ _).trans (min_le_right _ _)
  have lbc : min (min (a*c) (a*d)) (min (b*c) (b*d)) ≤ b*c :=
    (min_le_right _ _).trans (min_le_left _ _)
  have lbd : min (min (a*c) (a*d)) (min (b*c) (b*d)) ≤ b*d :=
    (min_le_right _ _).trans (min_le_right _ _)
  have uac : a*c ≤ max (max (a*c) (a*d)) (max (b*c) (b*d)) :=
    (le_max_left _ _).trans (le_max_left _ _)
  have uad : a*d ≤ max (max (a*c) (a*d)) (max (b*c) (b*d)) :=
    (le_max_right _ _).trans (le_max_left _ _)
  have ubc : b*c ≤ max (max (a*c) (a*d)) (max (b*c) (b*d)) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have ubd : b*d ≤ max (max (a*c) (a*d)) (max (b*c) (b*d)) :=
    (le_max_right _ _).trans (le_max_right _ _)
  by_cases hxx : 0 ≤ x
  · constructor
    · have hxy : x*c ≤ x*y := mul_le_mul_of_nonneg_left hy.1 hxx
      by_cases hcc : 0 ≤ c
      · exact lac.trans ((mul_le_mul_of_nonneg_right hx.1 hcc).trans hxy)
      · exact lbc.trans ((mul_le_mul_of_nonpos_right hx.2 (le_of_not_ge hcc)).trans hxy)
    · have hxy : x*y ≤ x*d := mul_le_mul_of_nonneg_left hy.2 hxx
      by_cases hdd : 0 ≤ d
      · exact hxy.trans ((mul_le_mul_of_nonneg_right hx.2 hdd).trans ubd)
      · exact hxy.trans ((mul_le_mul_of_nonpos_right hx.1 (le_of_not_ge hdd)).trans uad)
  · have hxx' : x ≤ 0 := le_of_not_ge hxx
    constructor
    · have hxy : x*d ≤ x*y := mul_le_mul_of_nonpos_left hy.2 hxx'
      by_cases hdd : 0 ≤ d
      · exact lad.trans ((mul_le_mul_of_nonneg_right hx.1 hdd).trans hxy)
      · exact lbd.trans ((mul_le_mul_of_nonpos_right hx.2 (le_of_not_ge hdd)).trans hxy)
    · have hxy : x*y ≤ x*c := mul_le_mul_of_nonpos_left hy.1 hxx'
      by_cases hcc : 0 ≤ c
      · exact hxy.trans ((mul_le_mul_of_nonneg_right hx.2 hcc).trans ubc)
      · exact hxy.trans ((mul_le_mul_of_nonpos_right hx.1 (le_of_not_ge hcc)).trans uac)

/-- The interval product encloses the product of the two enclosed real numbers for arbitrary signs. -/
theorem Contains.mul {I J : RatInterval} {x y : ℝ}
    (hx : I.Contains x) (hy : J.Contains y) : (I.mul J).Contains (x * y) := by
  simpa only [RatInterval.mul, Contains, RatInterval.lower, RatInterval.upper,
    Rat.cast_min, Rat.cast_max, Rat.cast_mul] using
    product_bounds hx hy

/-- Scaling an interval by a rational number encloses the real product with that scalar. -/
theorem Contains.scale {I : RatInterval} {x : ℝ}
    (hx : I.Contains x) (q : ℚ) : (scale q I).Contains ((q : ℝ) * x) :=
  (contains_point q).mul hx

/-- Halving an interval encloses the enclosed real number divided by two. -/
theorem Contains.half {I : RatInterval} {x : ℝ}
    (hx : I.Contains x) : I.half.Contains (x / 2) := by
  have h : ((1 / 2 : ℚ) : ℝ) = (2 : ℝ)⁻¹ := by norm_num
  rw [div_eq_mul_inv, mul_comm x, ← h]
  exact hx.scale (1 / 2)

/-- Soundness of any outward enclosure proposed by an integer-square-root routine.
The endpoint checks are rational inequalities suitable for kernel evaluation. -/
theorem contains_sqrt {I J : RatInterval} {x : ℝ} (hx : I.Contains x)
    (hLowerNonneg : 0 ≤ J.lower) (hInputNonneg : 0 ≤ I.lower)
    (hLowerSquare : J.lower ^ 2 ≤ I.lower)
    (hUpperNonneg : 0 ≤ J.upper) (hUpperSquare : I.upper ≤ J.upper ^ 2) :
    J.Contains (Real.sqrt x) := by
  constructor
  · apply (Real.le_sqrt (by exact_mod_cast hLowerNonneg)
      ((by exact_mod_cast hInputNonneg : (0 : ℝ) ≤ I.lower).trans hx.1)).2
    exact (by exact_mod_cast hLowerSquare : (J.lower : ℝ) ^ 2 ≤ I.lower).trans hx.1
  · apply (Real.sqrt_le_left (by exact_mod_cast hUpperNonneg)).2
    exact hx.2.trans (by exact_mod_cast hUpperSquare)

/-- Finite rational checks sufficient for an outward square-root enclosure. -/
def SqrtCheck (I J : RatInterval) : Prop :=
  0 ≤ J.lower ∧ 0 ≤ I.lower ∧ J.lower ^ 2 ≤ I.lower ∧
    0 ≤ J.upper ∧ I.upper ≤ J.upper ^ 2

/-- Decide the five rational square-root bounds. -/
instance instDecidableSqrtCheck (I J : RatInterval) : Decidable (SqrtCheck I J) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

/-- A checked square-root interval contains the square root of each enclosed input. -/
theorem sqrtCheck_sound {I J : RatInterval} {x : ℝ}
    (hx : I.Contains x) (h : SqrtCheck I J) : J.Contains (Real.sqrt x) :=
  RatInterval.contains_sqrt hx h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

/-- Moving both endpoints outward preserves enclosure. -/
theorem Contains.weaken {I J : RatInterval} {x : ℝ} (hx : I.Contains x)
    (hLower : J.lower ≤ I.lower) (hUpper : I.upper ≤ J.upper) : J.Contains x :=
  ⟨(by exact_mod_cast hLower : (J.lower : ℝ) ≤ I.lower).trans hx.1,
    hx.2.trans (by exact_mod_cast hUpper : (I.upper : ℝ) ≤ J.upper)⟩

/-- A strictly positive lower endpoint implies that the enclosed real number is positive. -/
theorem Contains.positive {I : RatInterval} {x : ℝ} (hx : I.Contains x)
    (hLower : 0 < I.lower) : 0 < x :=
  (by exact_mod_cast hLower : (0 : ℝ) < I.lower).trans_le hx.1

/-- Exact interval accumulation. Any outward rounding is checked separately by `weaken`. -/
def sum (boxes : List RatInterval) : RatInterval := boxes.foldr RatInterval.add (point 0)

/-- Pairwise containment of aligned lists certifies the sum of the real list. -/
theorem Contains.sum {boxes : List RatInterval} {values : List ℝ}
    (h : List.Forall₂ RatInterval.Contains boxes values) :
    (RatInterval.sum boxes).Contains values.sum := by
  induction h with
  | nil => simpa only [RatInterval.sum, List.foldr_nil, List.sum_nil,
      Rat.cast_zero] using contains_point 0
  | cons hx _ ih => exact hx.add ih

/-- Pointwise containment on a list certifies the sum of the corresponding real values. -/
theorem contains_sum_map {ι : Type*} (l : List ι)
    (boxes : ι → RatInterval) (values : ι → ℝ)
    (h : ∀ i ∈ l, (boxes i).Contains (values i)) :
    (RatInterval.sum (l.map boxes)).Contains (l.map values).sum := by
  induction l with
  | nil => simpa only [List.map_nil, RatInterval.sum, List.foldr_nil,
      List.sum_nil, Rat.cast_zero] using contains_point 0
  | cons i l ih =>
    exact (h i (List.mem_cons_self)).add
      (ih (fun j hj ↦ h j (List.mem_cons_of_mem i hj)))

/-- Sum the lower and upper endpoints separately over a finite index set. -/
def finsetSum {ι : Type*} (s : Finset ι) (boxes : ι → RatInterval) : RatInterval :=
  ⟨∑ i ∈ s, (boxes i).lower, ∑ i ∈ s, (boxes i).upper⟩

/-- Pointwise containment on a finite index set certifies the corresponding real sum. -/
theorem contains_finsetSum {ι : Type*} (s : Finset ι)
    (boxes : ι → RatInterval) (values : ι → ℝ)
    (h : ∀ i ∈ s, (boxes i).Contains (values i)) :
    (finsetSum s boxes).Contains (∑ i ∈ s, values i) := by
  constructor
  · change ((∑ i ∈ s, (boxes i).lower : ℚ) : ℝ) ≤ ∑ i ∈ s, values i
    push_cast
    exact Finset.sum_le_sum (fun i hi ↦ (h i hi).1)
  · change (∑ i ∈ s, values i) ≤ ((∑ i ∈ s, (boxes i).upper : ℚ) : ℝ)
    push_cast
    exact Finset.sum_le_sum (fun i hi ↦ (h i hi).2)

end RatInterval
