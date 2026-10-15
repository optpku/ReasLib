module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Ring.Int.Field
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Real.Sqrt
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Rat.Cast.Order

public import ReasLib.Order.OrderedSet
public import ReasLib.Algebra.Field.Axioms
public import ReasLib.Algebra.Order.OrderedField

@[expose] public section Chap01
section Section01

universe u

/- Definition 1.1.1: An ordered set is a set `S` with a relation `<` such that
(i) (trichotomy) for all `x y ∈ S`, exactly one of `x < y`, `x = y`, or `y < x`
holds, and (ii) (transitivity) if `x < y` and `y < z` then `x < z`. We write
`x ≤ y` if `x < y` or `x = y`, and define `>`, `≥` analogously. -/
#check (OrderedSet : Type u → Type u)

/- The weak order associated to an ordered set. -/
#check (OrderedSet.le : ∀ {α : Type u}, OrderedSet α → α → α → Prop)

/- The axioms of an ordered set give a strict total order in mathlib's sense. -/
#check (OrderedSet.toStrictTotalOrder : ∀ {α : Type u} (S : OrderedSet α), IsStrictTotalOrder α S.lt)

/- A strict total order in mathlib yields the ordered-set structure described
in Definition 1.1.1. -/
#check (OrderedSet.ofStrictTotalOrder : ∀ {α : Type u} {lt : α → α → Prop}, IsStrictTotalOrder α lt → OrderedSet α)

/-! Definition 1.1.2: For a subset `E` of an ordered set `S`, (i) `E` is
bounded above if there is `b` with `x ≤ b` for all `x ∈ E`, and such a `b` is an
upper bound; (ii) `E` is bounded below if there is `b` with `x ≥ b` for all
`x ∈ E`, and such a `b` is a lower bound; (iii) an upper bound `b₀` is a least
upper bound (supremum) if `b₀ ≤ b` for all upper bounds `b`, written
`sup E = b₀`; (iv) a lower bound `b₀` is a greatest lower bound (infimum) if
`b ≤ b₀` for all lower bounds `b`, written `inf E = b₀`. A set bounded above and
below is called bounded. -/

/- An element bounding every member of `E` above. -/
#check (OrderedSet.IsUpperBound : ∀ {α : Type u} (S : OrderedSet α) (E : Set α), α → Prop)

/- An element bounding every member of `E` below. -/
#check (OrderedSet.IsLowerBound : ∀ {α : Type u} (S : OrderedSet α) (E : Set α), α → Prop)

/- Existence of an upper bound for `E`. -/
#check (OrderedSet.BoundedAbove : ∀ {α : Type u} (S : OrderedSet α) (E : Set α), Prop)

/- Existence of a lower bound for `E`. -/
#check (OrderedSet.BoundedBelow : ∀ {α : Type u} (S : OrderedSet α) (E : Set α), Prop)

/- An upper bound that is minimal among all upper bounds. -/
#check (OrderedSet.IsLeastUpperBound : ∀ {α : Type u} (S : OrderedSet α) (E : Set α), α → Prop)

/- A lower bound that is maximal among all lower bounds. -/
#check (OrderedSet.IsGreatestLowerBound : ∀ {α : Type u} (S : OrderedSet α) (E : Set α), α → Prop)

/- A set that is both bounded above and bounded below. -/
#check (OrderedSet.Bounded : ∀ {α : Type u} (S : OrderedSet α) (E : Set α), Prop)

/- Definition 1.1.2: the least upper bound is called the supremum. -/
#check (OrderedSet.supremum : ∀ {α : Type u} (S : OrderedSet α) (E : Set α), (∃ b₀, OrderedSet.IsLeastUpperBound (S := S) (E := E) b₀) → α)

/- Definition 1.1.2: the greatest lower bound is called the infimum. -/
#check (OrderedSet.infimum : ∀ {α : Type u} (S : OrderedSet α) (E : Set α), (∃ b₀, OrderedSet.IsGreatestLowerBound (S := S) (E := E) b₀) → α)

/- Definition 1.1.2: the chosen supremum is a least upper bound. -/
#check (OrderedSet.supremum_spec : ∀ {α : Type u} (S : OrderedSet α) (E : Set α) (h : ∃ b₀, OrderedSet.IsLeastUpperBound (S := S) (E := E) b₀), OrderedSet.IsLeastUpperBound (S := S) (E := E) (OrderedSet.supremum (S := S) (E := E) h))

/- Definition 1.1.2: the chosen infimum is a greatest lower bound. -/
#check (OrderedSet.infimum_spec : ∀ {α : Type u} (S : OrderedSet α) (E : Set α) (h : ∃ b₀, OrderedSet.IsGreatestLowerBound (S := S) (E := E) b₀), OrderedSet.IsGreatestLowerBound (S := S) (E := E) (OrderedSet.infimum (S := S) (E := E) h))

/- Definition 1.1.3: An ordered set has the least-upper-bound property if
every nonempty subset that is bounded above has a least upper bound (supremum)
in the set. -/
#check (OrderedSet.LeastUpperBoundProperty : ∀ {α : Type u} (S : OrderedSet α), Prop)

/- Comparison of the ordered-set boundedness predicate with Mathlib's `BddAbove`. -/
#check (OrderedSet.boundedAbove_iff_bddAbove : ∀ {α : Type u} (S : OrderedSet α) (E : Set α) [Preorder α] (hle : ∀ x y, S.le x y ↔ x ≤ y), OrderedSet.BoundedAbove (S := S) (E := E) ↔ BddAbove E)

/- Comparison of the ordered-set boundedness predicate with Mathlib's `BddBelow`. -/
#check (OrderedSet.boundedBelow_iff_bddBelow : ∀ {α : Type u} (S : OrderedSet α) (E : Set α) [Preorder α] (hle : ∀ x y, S.le x y ↔ x ≤ y), OrderedSet.BoundedBelow (S := S) (E := E) ↔ BddBelow E)

/- Comparison of the ordered-set least upper bound with Mathlib's `IsLUB`. -/
#check (OrderedSet.leastUpperBound_iff_isLUB : ∀ {α : Type u} (S : OrderedSet α) (E : Set α) [Preorder α] {b₀ : α} (hle : ∀ x y, S.le x y ↔ x ≤ y), OrderedSet.IsLeastUpperBound (S := S) (E := E) b₀ ↔ IsLUB E b₀)

/- Comparison of the ordered-set greatest lower bound with Mathlib's `IsGLB`. -/
#check (OrderedSet.greatestLowerBound_iff_isGLB : ∀ {α : Type u} (S : OrderedSet α) (E : Set α) [Preorder α] {b₀ : α} (hle : ∀ x y, S.le x y ↔ x ≤ y), OrderedSet.IsGreatestLowerBound (S := S) (E := E) b₀ ↔ IsGLB E b₀)

/- Comparison of the ordered-set least-upper-bound property with the Mathlib
formulation in terms of `IsLUB`. -/
#check (OrderedSet.leastUpperBoundProperty_iff : ∀ {α : Type u} (S : OrderedSet α) [Preorder α] (hle : ∀ x y, S.le x y ↔ x ≤ y), OrderedSet.LeastUpperBoundProperty (S := S) ↔ ∀ {E : Set α}, E.Nonempty → BddAbove E → ∃ b₀, IsLUB E b₀)

/-- Example 1.1.4: The subset `{x : ℚ | x^2 < 2}` has no supremum in `ℚ`, so
`ℚ` does not have the least-upper-bound property.  Equivalently, there is no
rational square root of `2`. -/
theorem rat_sq_lt_two_has_no_sup :
    ¬ ∃ q : ℚ, IsLUB {x : ℚ | x * x < (2 : ℚ)} q := by
  classical
  intro h
  rcases h with ⟨q, hq⟩
  let S : Set ℚ := {x : ℚ | x * x < (2 : ℚ)}
  have h_upper : ∀ ⦃x : ℚ⦄, x ∈ S → x ≤ q := by
    intro x hx
    exact hq.1 hx
  have h_least : ∀ ⦃b : ℚ⦄, b ∈ upperBounds S → q ≤ b := by
    intro b hb
    exact hq.2 hb
  have h_one_mem : (1 : ℚ) ∈ S := by
    change (1 : ℚ) * 1 < 2
    norm_num
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one (h_upper h_one_mem)
  have hmem_lt_sqrt :
      ∀ {x : ℚ}, x ∈ S → (x : ℝ) < Real.sqrt 2 := by
    intro x hx
    have hx' : (x : ℝ) ^ 2 < (2 : ℝ) := by
      have hx'' : (x : ℝ) * (x : ℝ) < (2 : ℝ) := by exact_mod_cast hx
      simpa [pow_two] using hx''
    have hx_sq : (x : ℝ) ^ 2 < (Real.sqrt 2) ^ 2 := by
      simpa [Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))] using hx'
    have h_abs : |(x : ℝ)| < Real.sqrt 2 := by
      have h_abs' := (sq_lt_sq.mp hx_sq)
      have h_abs_sqrt : |Real.sqrt 2| = Real.sqrt 2 :=
        abs_of_nonneg (Real.sqrt_nonneg _)
      simpa [h_abs_sqrt] using h_abs'
    exact (abs_lt.mp h_abs).2
  by_cases hlt : (q : ℝ) < Real.sqrt 2
  · obtain ⟨r, hqr, hrlt⟩ := exists_rat_btwn hlt
    have hr_pos : 0 < (r : ℝ) := lt_trans (by exact_mod_cast hq_pos) hqr
    have hr_sq : (r : ℝ) ^ 2 < (2 : ℝ) := by
      have hr_sq' : (r : ℝ) ^ 2 < (Real.sqrt 2) ^ 2 := by
        have hr_abs : |(r : ℝ)| < |Real.sqrt 2| := by
          have hr_abs_r : |(r : ℝ)| = (r : ℝ) := abs_of_nonneg (le_of_lt hr_pos)
          have hs_abs : |Real.sqrt 2| = Real.sqrt 2 :=
            abs_of_nonneg (Real.sqrt_nonneg _)
          simpa [hr_abs_r, hs_abs] using hrlt
        exact (sq_lt_sq.mpr hr_abs)
      have hsqrt_sq : (Real.sqrt 2) ^ 2 = (2 : ℝ) := by
        have : 0 ≤ (2 : ℝ) := by norm_num
        simp
      simpa [hsqrt_sq] using hr_sq'
    have hr_mem : r ∈ S := by
      have hr_mul : (r : ℝ) * (r : ℝ) < (2 : ℝ) := by simpa [pow_two] using hr_sq
      have hr_rat : r * r < (2 : ℚ) := by exact_mod_cast hr_mul
      simpa [S] using hr_rat
    have hr_le_q : r ≤ q := h_upper hr_mem
    have hqr' : q < r := by exact_mod_cast hqr
    exact (not_lt_of_ge hr_le_q) hqr'
  · have hge : Real.sqrt 2 ≤ (q : ℝ) := le_of_not_gt hlt
    rcases lt_or_eq_of_le hge with hgt | hEq
    · obtain ⟨r, hr_gt, hr_lt_q⟩ := exists_rat_btwn hgt
      have hr_upper : r ∈ upperBounds S := by
        intro x hx
        have hx_lt : (x : ℝ) < r := lt_trans (hmem_lt_sqrt hx) hr_gt
        exact le_of_lt (by exact_mod_cast hx_lt)
      have hq_le_r : q ≤ r := h_least hr_upper
      have hr_lt_q' : r < q := by exact_mod_cast hr_lt_q
      exact (not_lt_of_ge hq_le_r) hr_lt_q'
    · exact (irrational_sqrt_two.ne_rat q) (by simp [hEq.symm])

/-- No rational number has square equal to `2`. -/
theorem rational_sq_eq_two_absurd : ¬ ∃ x : ℚ, x * x = (2 : ℚ) := by
  intro h
  rcases h with ⟨q, hq⟩
  have hsq_real : (q : ℝ) * (q : ℝ) = (2 : ℝ) := by exact_mod_cast hq
  have hsq_abs : Real.sqrt 2 = |(q : ℝ)| := by
    have hsq_pow : (q : ℝ) ^ 2 = (2 : ℝ) := by simpa [pow_two] using hsq_real
    have hsq_rt : Real.sqrt 2 = Real.sqrt ((q : ℝ) ^ 2) := by simp [hsq_pow]
    simpa [Real.sqrt_sq_eq_abs] using hsq_rt
  exact (irrational_sqrt_two.ne_rat (|q|)) (by simpa [Rat.cast_abs] using hsq_abs)

/- Definition 1.1.5: A field is a set `F` with addition and multiplication such
that (A1) if `x,y ∈ F` then `x + y ∈ F`; (A2) addition is commutative; (A3)
addition is associative; (A4) there is `0 ∈ F` with `0 + x = x`; (A5) every
`x` has an additive inverse `-x` with `x + (-x) = 0`; (M1) if `x,y ∈ F` then
`x * y ∈ F`; (M2) multiplication is commutative; (M3) multiplication is
associative; (M4) there is `1 ∈ F` with `1 * x = x` and `1 ≠ 0`; (M5) every
`x ≠ 0` has a multiplicative inverse `x⁻¹` with `x * x⁻¹ = 1`; and (D)
distributivity `x * (y + z) = x * y + x * z` holds. -/
#check (FieldAxioms : ∀ (F : Type u) [Add F] [Mul F] [Zero F] [One F] [Neg F] [Inv F], Prop)

/- Mathlib's `Field` structure satisfies the axioms in Definition 1.1.5. -/
#check (field_axioms_of_field : ∀ (F : Type u) [Field F], FieldAxioms F)

/- From the field axioms we can derive the right identity for addition. -/
#check (FieldAxioms.add_zero : ∀ (F : Type u) [Add F] [Mul F] [Zero F] [One F] [Neg F] [Inv F] (h : FieldAxioms F) (x : F), x + 0 = x)

/- From the field axioms we can derive right multiplication by `1`. -/
#check (FieldAxioms.mul_one : ∀ (F : Type u) [Add F] [Mul F] [Zero F] [One F] [Neg F] [Inv F] (h : FieldAxioms F) (x : F), x * 1 = x)

/- From the field axioms we obtain right distributivity. -/
#check (FieldAxioms.right_distrib : ∀ (F : Type u) [Add F] [Mul F] [Zero F] [One F] [Neg F] [Inv F] (h : FieldAxioms F) (x y z : F), (x + y) * z = x * z + y * z)

/- From the field axioms we can show that `x * 0 = 0`. -/
#check (FieldAxioms.mul_zero : ∀ (F : Type u) [Add F] [Mul F] [Zero F] [One F] [Neg F] [Inv F] (h : FieldAxioms F) (x : F), x * 0 = 0)

/- From the field axioms we can show that `0 * x = 0`. -/
#check (FieldAxioms.zero_mul : ∀ (F : Type u) [Add F] [Mul F] [Zero F] [One F] [Neg F] [Inv F] (h : FieldAxioms F) (x : F), 0 * x = 0)

/- Construct a mathlib `Field` structure from the axioms in Definition 1.1.5. -/
#check (field_structure_from_axioms : ∀ (F : Type u) [Add F] [Mul F] [Zero F] [One F] [Neg F] [Inv F] (h : FieldAxioms F), Field F)

/- The axioms in Definition 1.1.5 recover the existence of a mathlib `Field`
structure. -/
#check (field_of_field_axioms : ∀ (F : Type u) [Add F] [Mul F] [Zero F] [One F] [Neg F] [Inv F] (h : FieldAxioms F), Nonempty (Field F))

/- The book's axioms for a field are equivalent to the existence of a mathlib
`Field` structure using the same operations. -/
#check (field_iff_field_axioms : ∀ (F : Type u), (∃ inst : Field F, (by let _ : Field F := inst; exact FieldAxioms (F := F))) ↔ Nonempty (Field F))

/-- Example 1.1.6: The rationals `ℚ` form a field, while the integers `ℤ`
fail axiom (M5) because `2` has no multiplicative inverse; this is the only
field axiom that does not hold for `ℤ`. -/
theorem rationals_field : Nonempty (Field ℚ) := by
  exact ⟨inferInstance⟩

/-- The multiplicative inverse required by (M5) for `2 : ℤ` does not exist. -/
theorem two_mul_eq_one_int_absurd : ¬ ∃ x : ℤ, (2 : ℤ) * x = 1 := by
  intro h
  rcases h with ⟨x, hx⟩
  have hdiv : (2 : ℤ) ∣ (1 : ℤ) := ⟨x, hx.symm⟩
  have : False := by
    norm_num at hdiv
  exact this

/- The usual ring structure on the integers does not extend to a field
structure. -/
#check (Int.not_isField : ¬ IsField ℤ)

/- Definition 1.1.7: An ordered field is a field equipped with a strict total
order such that (i) `x < y` implies `x + z < y + z` for all `x y z`, and
(ii) `0 < x` and `0 < y` imply `0 < x * y`. Elements with `0 < x` are positive,
those with `x < 0` are negative, `0 < x ∨ x = 0` are nonnegative, and
`x < 0 ∨ x = 0` are nonpositive. -/
#check (OrderedFieldAxioms : ∀ (F : Type u) [Field F] [LT F], Prop)

/- Build ordered-field axioms from a strict total order, its compatibility
with addition, and positivity of multiplication. -/
#check (OrderedFieldAxioms.of : ∀ {F : Type u} [Field F] [LT F], IsStrictTotalOrder F (fun x y => x < y) → (∀ {x y z : F}, x < y → x + z < y + z) → (∀ {x y : F}, 0 < x → 0 < y → 0 < x * y) → OrderedFieldAxioms F)

section OrderedFieldTerminology

variable (F : Type u) [Field F] [LT F]

/-- An element is positive if it is greater than zero. -/
def isPositive (x : F) : Prop :=
  0 < x

/-- An element is negative if it is less than zero. -/
def isNegative (x : F) : Prop :=
  x < 0

/-- An element is nonnegative if it is positive or zero. -/
def isNonnegative (x : F) : Prop :=
  0 < x ∨ x = 0

/-- An element is nonpositive if it is negative or zero. -/
def isNonpositive (x : F) : Prop :=
  x < 0 ∨ x = 0

end OrderedFieldTerminology

/- Mathlib's ordered ring structure (`Field` together with a linear order and
compatibility axioms) satisfies the ordered-field axioms in Definition 1.1.7. -/
#check (orderedFieldAxioms_of_isStrictOrderedRing : ∀ (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F], OrderedFieldAxioms F)

/- The book's ordered-field axioms are equivalent to the existence of a mathlib
structure using the same operations. -/
#check (orderedField_iff_isStrictOrderedRing : ∀ (F : Type u) [Field F] [LinearOrder F], OrderedFieldAxioms F ↔ IsStrictOrderedRing F)

section OrderedFieldInequalities

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {x y z w : F}

/-- Proposition 1.1.8: Let `F` be an ordered field and `x y z w ∈ F`.
(i) If `x > 0`, then `-x < 0` (and conversely).
(ii) If `x > 0` and `y < z`, then `x * y < x * z`.
(iii) If `x < 0` and `y < z`, then `x * y > x * z`.
(iv) If `x ≠ 0`, then `x^2 > 0`.
(v) If `0 < x < y`, then `0 < 1 / y < 1 / x`.
(vi) If `0 < x < y`, then `x^2 < y^2`.
(vii) If `x ≤ y` and `z ≤ w`, then `x + z ≤ y + w`. -/
theorem orderedField_neg_of_pos_iff : x > 0 ↔ -x < 0 := by
  -- `0 < x` is equivalent to `-x < 0` via the positivity of a double negation
  simp

theorem orderedField_mul_lt_mul_left_of_pos (hx : 0 < x) (hyz : y < z) :
    x * y < x * z := by
  exact mul_lt_mul_of_pos_left hyz hx

theorem orderedField_mul_gt_mul_left_of_neg (hx : x < 0) (hyz : y < z) :
    x * y > x * z := by
  exact mul_lt_mul_of_neg_left hyz hx

theorem orderedField_sq_pos_of_ne_zero (hx : x ≠ 0) : x ^ 2 > 0 := by
  simpa using (sq_pos_of_ne_zero hx)

theorem orderedField_inv_bounds_of_lt (hx : 0 < x) (hxy : x < y) :
    0 < (1 / y) ∧ 1 / y < 1 / x := by
  have hy : 0 < y := lt_trans hx hxy
  have hinv_y : 0 < (1 / y) := by
    simpa [one_div] using inv_pos.mpr hy
  have hinv_lt : 1 / y < 1 / x := by
    simpa [one_div] using (one_div_lt_one_div_of_lt hx hxy)
  exact ⟨hinv_y, hinv_lt⟩

theorem orderedField_sq_lt_sq_of_pos_of_lt (hx : 0 < x) (hxy : x < y) :
    x ^ 2 < y ^ 2 := by
  have hy : 0 < y := lt_trans hx hxy
  have h₁ : x * x < x * y := mul_lt_mul_of_pos_left hxy hx
  have h₂ : x * y < y * y := mul_lt_mul_of_pos_right hxy hy
  have hxy' : x * x < y * y := lt_trans h₁ h₂
  simpa [pow_two] using hxy'

theorem orderedField_add_le_add (hxy : x ≤ y) (hzw : z ≤ w) :
    x + z ≤ y + w := by
  exact add_le_add hxy hzw

end OrderedFieldInequalities

/-- Proposition 1.1.9: In an ordered field, if `x * y > 0` then either both
`x` and `y` are positive or both are negative. -/
theorem pos_mul_same_sign {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {x y : F}
    (h : x * y > 0) :
    (0 < x ∧ 0 < y) ∨ (x < 0 ∧ y < 0) := by
  -- Directly unpack the characterization of a positive product.
  simpa using (mul_pos_iff.mp h)

/-- Example 1.1.10: The complex numbers `ℂ = {x + iy | x y ∈ ℝ}` satisfy
`I^2 = -1` and form a field.  No ordering of `ℂ` can make it an ordered field:
in every ordered field, `-1 < 0` and squares of nonzero elements are positive,
but `(I : ℂ)^2 = -1`. -/
theorem complex_field : Nonempty (Field ℂ) := by
  exact ⟨inferInstance⟩

lemma complex_I_square_pos [LinearOrder ℂ] [IsStrictOrderedRing ℂ] :
    (0 : ℂ) < (Complex.I : ℂ) ^ 2 := by
  simpa using
    (orderedField_sq_pos_of_ne_zero (x := (Complex.I : ℂ)) Complex.I_ne_zero)

/-- There is no way to equip `ℂ` with a linear order making it an ordered
field. -/
theorem complex_not_linearOrderedField :
    ¬ ∃ _ : LinearOrder ℂ, IsStrictOrderedRing ℂ := by
  intro h
  rcases h with ⟨hlin, hstrict⟩
  -- Use the order from the hypothesis in the rest of the argument.
  let _ : LinearOrder ℂ := hlin
  let _ : IsStrictOrderedRing ℂ := hstrict
  -- In any ordered field, the square of a nonzero element is positive.
  have hpos : (0 : ℂ) < (-1) := by
    have hIpos : (0 : ℂ) < (Complex.I : ℂ) ^ 2 := complex_I_square_pos
    simpa [Complex.I_sq] using hIpos
  -- But `-1` is negative because `1` is positive.
  have hneg : (-1 : ℂ) < 0 :=
    (orderedField_neg_of_pos_iff (x := (1 : ℂ))).1 (show (0 : ℂ) < 1 from zero_lt_one)
  exact (lt_asymm hneg hpos).elim

/- Proposition 1.1.11: In an ordered field with the least-upper-bound
property, every nonempty subset that is bounded below has an infimum. -/
#check (infimum_exists_of_bddBelow : ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F], (∀ {E : Set F}, E.Nonempty → BddAbove E → ∃ b₀, IsLUB E b₀) → ∀ {A : Set F}, A.Nonempty → BddBelow A → ∃ infA, IsGLB A infA)

end Section01
end Chap01
