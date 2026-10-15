import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap01.section01
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_207eade1ac781099bc166d4f





section Chap01
section Section01

universe u

/-  Definition 1.1.1: An ordered set is a set `S` with a relation `<` such that
(i) (trichotomy) for all `x y ∈ S`, exactly one of `x < y`, `x = y`, or `y < x`
holds, and (ii) (transitivity) if `x < y` and `y < z` then `x < z`. We write
`x ≤ y` if `x < y` or `x = y`, and define `>`, `≥` analogously. -/

namespace OrderedSet

variable {α : Type u} (S : OrderedSet α)

/-  The weak order associated to an ordered set. -/

def recovered_1 (x y : α) : Prop :=
  S.lt x y ∨ x = y

/-  The axioms of an ordered set give a strict total order in mathlib's sense. -/

example : @OrderedSet.recovered_1 = @_root_.OrderedSet.le := rfl
#print axioms OrderedSet.recovered_1
abbrev le := @OrderedSet.recovered_1

theorem recovered_2 : IsStrictTotalOrder α S.lt := by
  first
  | exact _root_.OrderedSet.toStrictTotalOrder
  | solve | apply _root_.OrderedSet.toStrictTotalOrder <;> assumption

#print axioms OrderedSet.recovered_2

def recovered_3 {lt : α → α → Prop}
    (h : IsStrictTotalOrder α lt) : OrderedSet α := by
  refine { lt := lt, trichotomous := ?_, irrefl := ?_, trans := ?_ }
  · intro a b
    by_cases hab : lt a b
    · exact Or.inl hab
    by_cases hba : lt b a
    · exact Or.inr (Or.inr hba)
    · exact Or.inr (Or.inl (h.trichotomous a b hab hba))
  · exact h.irrefl
  · intro x y z hxy hyz
    exact h.trans x y z hxy hyz


example : @OrderedSet.recovered_3 = @_root_.OrderedSet.ofStrictTotalOrder := rfl
#print axioms OrderedSet.recovered_3
abbrev ofStrictTotalOrder := @OrderedSet.recovered_3
end OrderedSet

/-! Definition 1.1.2: For a subset `E` of an ordered set `S`, (i) `E` is
bounded above if there is `b` with `x ≤ b` for all `x ∈ E`, and such a `b` is an
upper bound; (ii) `E` is bounded below if there is `b` with `x ≥ b` for all
`x ∈ E`, and such a `b` is a lower bound; (iii) an upper bound `b₀` is a least
upper bound (supremum) if `b₀ ≤ b` for all upper bounds `b`, written
`sup E = b₀`; (iv) a lower bound `b₀` is a greatest lower bound (infimum) if
`b ≤ b₀` for all lower bounds `b`, written `inf E = b₀`. A set bounded above and
below is called bounded. -/
namespace OrderedSet

variable {α : Type u} (S : OrderedSet α) (E : Set α)

/-  An element bounding every member of `E` above. -/

def recovered_4 (b : α) : Prop :=
  ∀ ⦃x⦄, x ∈ E → S.le x b

/-  An element bounding every member of `E` below. -/

example : @OrderedSet.recovered_4 = @_root_.OrderedSet.IsUpperBound := rfl
#print axioms OrderedSet.recovered_4
abbrev IsUpperBound := @OrderedSet.recovered_4

def recovered_5 (b : α) : Prop :=
  ∀ ⦃x⦄, x ∈ E → S.le b x

/-  Existence of an upper bound for `E`. -/

example : @OrderedSet.recovered_5 = @_root_.OrderedSet.IsLowerBound := rfl
#print axioms OrderedSet.recovered_5
abbrev IsLowerBound := @OrderedSet.recovered_5

def recovered_6 : Prop :=
  ∃ b, IsUpperBound (S := S) (E := E) b

/-  Existence of a lower bound for `E`. -/

example : @OrderedSet.recovered_6 = @_root_.OrderedSet.BoundedAbove := rfl
#print axioms OrderedSet.recovered_6
abbrev BoundedAbove := @OrderedSet.recovered_6

def recovered_7 : Prop :=
  ∃ b, IsLowerBound (S := S) (E := E) b

/-  An upper bound that is minimal among all upper bounds. -/

example : @OrderedSet.recovered_7 = @_root_.OrderedSet.BoundedBelow := rfl
#print axioms OrderedSet.recovered_7
abbrev BoundedBelow := @OrderedSet.recovered_7

def recovered_8 (b₀ : α) : Prop :=
  IsUpperBound (S := S) (E := E) b₀ ∧
    ∀ b, IsUpperBound (S := S) (E := E) b → S.le b₀ b

/-  A lower bound that is maximal among all lower bounds. -/

example : @OrderedSet.recovered_8 = @_root_.OrderedSet.IsLeastUpperBound := rfl
#print axioms OrderedSet.recovered_8
abbrev IsLeastUpperBound := @OrderedSet.recovered_8

def recovered_9 (b₀ : α) : Prop :=
  IsLowerBound (S := S) (E := E) b₀ ∧
    ∀ b, IsLowerBound (S := S) (E := E) b → S.le b b₀

/-  A set that is both bounded above and bounded below. -/

example : @OrderedSet.recovered_9 = @_root_.OrderedSet.IsGreatestLowerBound := rfl
#print axioms OrderedSet.recovered_9
abbrev IsGreatestLowerBound := @OrderedSet.recovered_9

def recovered_10 : Prop :=
  BoundedAbove (S := S) (E := E) ∧ BoundedBelow (S := S) (E := E)


example : @OrderedSet.recovered_10 = @_root_.OrderedSet.Bounded := rfl
#print axioms OrderedSet.recovered_10
abbrev Bounded := @OrderedSet.recovered_10

noncomputable def recovered_11 (h : ∃ b₀, IsLeastUpperBound (S := S) (E := E) b₀) :
    α :=
  Classical.choose h


example : @OrderedSet.recovered_11 = @_root_.OrderedSet.supremum := rfl
#print axioms OrderedSet.recovered_11
noncomputable abbrev supremum := @OrderedSet.recovered_11

noncomputable def recovered_12 (h : ∃ b₀, IsGreatestLowerBound (S := S) (E := E) b₀) :
    α :=
  Classical.choose h


example : @OrderedSet.recovered_12 = @_root_.OrderedSet.infimum := rfl
#print axioms OrderedSet.recovered_12
noncomputable abbrev infimum := @OrderedSet.recovered_12

lemma recovered_13 (h : ∃ b₀, IsLeastUpperBound (S := S) (E := E) b₀) :
    IsLeastUpperBound (S := S) (E := E) (supremum (S := S) (E := E) h) := by
  first
  | exact _root_.OrderedSet.supremum_spec
  | solve | apply _root_.OrderedSet.supremum_spec <;> assumption

#print axioms OrderedSet.recovered_13

lemma recovered_14 (h : ∃ b₀, IsGreatestLowerBound (S := S) (E := E) b₀) :
    IsGreatestLowerBound (S := S) (E := E) (infimum (S := S) (E := E) h) := by
  first
  | exact _root_.OrderedSet.infimum_spec
  | solve | apply _root_.OrderedSet.infimum_spec <;> assumption

#print axioms OrderedSet.recovered_14

def recovered_15 : Prop :=
  ∀ {E : Set α}, E.Nonempty →
    BoundedAbove (S := S) (E := E) →
    ∃ b₀, IsLeastUpperBound (S := S) (E := E) b₀


example : @OrderedSet.recovered_15 = @_root_.OrderedSet.LeastUpperBoundProperty := rfl
#print axioms OrderedSet.recovered_15
abbrev LeastUpperBoundProperty := @OrderedSet.recovered_15
section ComparisonWithMathlib

variable [Preorder α]


lemma recovered_16 (hle : ∀ x y, S.le x y ↔ x ≤ y) :
    BoundedAbove (S := S) (E := E) ↔ BddAbove E := by
  first
  | exact _root_.OrderedSet.boundedAbove_iff_bddAbove
  | solve | apply _root_.OrderedSet.boundedAbove_iff_bddAbove <;> assumption

#print axioms OrderedSet.recovered_16

lemma recovered_17 (hle : ∀ x y, S.le x y ↔ x ≤ y) :
    BoundedBelow (S := S) (E := E) ↔ BddBelow E := by
  first
  | exact _root_.OrderedSet.boundedBelow_iff_bddBelow
  | solve | apply _root_.OrderedSet.boundedBelow_iff_bddBelow <;> assumption

#print axioms OrderedSet.recovered_17

lemma recovered_18 {b₀ : α} (hle : ∀ x y, S.le x y ↔ x ≤ y) :
    IsLeastUpperBound (S := S) (E := E) b₀ ↔ IsLUB E b₀ := by
  first
  | exact _root_.OrderedSet.leastUpperBound_iff_isLUB
  | solve | apply _root_.OrderedSet.leastUpperBound_iff_isLUB <;> assumption

#print axioms OrderedSet.recovered_18

lemma recovered_19 {b₀ : α} (hle : ∀ x y, S.le x y ↔ x ≤ y) :
    IsGreatestLowerBound (S := S) (E := E) b₀ ↔ IsGLB E b₀ := by
  first
  | exact _root_.OrderedSet.greatestLowerBound_iff_isGLB
  | solve | apply _root_.OrderedSet.greatestLowerBound_iff_isGLB <;> assumption

#print axioms OrderedSet.recovered_19

lemma recovered_20 (hle : ∀ x y, S.le x y ↔ x ≤ y) :
    LeastUpperBoundProperty (S := S) ↔
      ∀ {E : Set α}, E.Nonempty → BddAbove E → ∃ b₀, IsLUB E b₀ := by
  first
  | exact _root_.OrderedSet.leastUpperBoundProperty_iff
  | solve | apply _root_.OrderedSet.leastUpperBoundProperty_iff <;> assumption

#print axioms OrderedSet.recovered_20
end ComparisonWithMathlib

end OrderedSet

/-  Example 1.1.4: The subset `{x : ℚ | x^2 < 2}` has no supremum in `ℚ`, so
`ℚ` does not have the least-upper-bound property.  Equivalently, there is no
rational square root of `2`. -/

theorem recovered_21 :
    ¬ ∃ q : ℚ, IsLUB {x : ℚ | x * x < (2 : ℚ)} q := by
  first
  | exact _root_.rat_sq_lt_two_has_no_sup
  | solve | apply _root_.rat_sq_lt_two_has_no_sup <;> assumption

#print axioms recovered_21

theorem recovered_22 : ¬ ∃ x : ℚ, x * x = (2 : ℚ) := by
  first
  | exact _root_.rational_sq_eq_two_absurd
  | solve | apply _root_.rational_sq_eq_two_absurd <;> assumption

#print axioms recovered_22
section FieldAxiomsSection

variable (F : Type u) [Add F] [Mul F] [Zero F] [One F] [Neg F] [Inv F]

/-  Definition 1.1.5: A field is a set `F` with addition and multiplication such
that (A1) if `x,y ∈ F` then `x + y ∈ F`; (A2) addition is commutative; (A3)
addition is associative; (A4) there is `0 ∈ F` with `0 + x = x`; (A5) every
`x` has an additive inverse `-x` with `x + (-x) = 0`; (M1) if `x,y ∈ F` then
`x * y ∈ F`; (M2) multiplication is commutative; (M3) multiplication is
associative; (M4) there is `1 ∈ F` with `1 * x = x` and `1 ≠ 0`; (M5) every
`x ≠ 0` has a multiplicative inverse `x⁻¹` with `x * x⁻¹ = 1`; and (D)
distributivity `x * (y + z) = x * y + x * z` holds. -/

variable (F : Type u)

/-  Mathlib's `Field` structure satisfies the axioms in Definition 1.1.5. -/

lemma recovered_24 [Field F] : FieldAxioms (F := F) := by
  first
  | exact _root_.field_axioms_of_field
  | solve | apply _root_.field_axioms_of_field <;> assumption

#print axioms recovered_24

lemma FieldAxioms.recovered_25 [Add F] [Mul F] [Zero F] [One F] [Neg F] [Inv F]
    (h : FieldAxioms (F := F)) (x : F) : x + 0 = x := by
  first
  | exact _root_.FieldAxioms.add_zero
  | solve | apply _root_.FieldAxioms.add_zero <;> assumption

#print axioms FieldAxioms.recovered_25

lemma FieldAxioms.recovered_26 [Add F] [Mul F] [Zero F] [One F] [Neg F] [Inv F]
    (h : FieldAxioms (F := F)) (x : F) : x * (1 : F) = x := by
  first
  | exact _root_.FieldAxioms.mul_one
  | solve | apply _root_.FieldAxioms.mul_one <;> assumption

#print axioms FieldAxioms.recovered_26

lemma FieldAxioms.recovered_27 [Add F] [Mul F] [Zero F] [One F] [Neg F] [Inv F]
    (h : FieldAxioms (F := F)) (x y z : F) :
    (x + y) * z = x * z + y * z := by
  first
  | exact _root_.FieldAxioms.right_distrib
  | solve | apply _root_.FieldAxioms.right_distrib <;> assumption

#print axioms FieldAxioms.recovered_27

lemma FieldAxioms.recovered_28 [Add F] [Mul F] [Zero F] [One F] [Neg F] [Inv F]
    (h : FieldAxioms (F := F)) (x : F) : x * (0 : F) = 0 := by
  first
  | exact _root_.FieldAxioms.mul_zero
  | solve | apply _root_.FieldAxioms.mul_zero <;> assumption

#print axioms FieldAxioms.recovered_28

lemma FieldAxioms.recovered_29 [Add F] [Mul F] [Zero F] [One F] [Neg F] [Inv F]
    (h : FieldAxioms (F := F)) (x : F) : (0 : F) * x = 0 := by
  first
  | exact _root_.FieldAxioms.zero_mul
  | solve | apply _root_.FieldAxioms.zero_mul <;> assumption

#print axioms FieldAxioms.recovered_29

noncomputable def recovered_30 [Add F] [Mul F] [Zero F] [One F] [Neg F] [Inv F]
    (h : FieldAxioms (F := F)) : Field F := by
  classical
  -- First, build the commutative-ring structure from the axioms.
  let h_neg_add_cancel : ∀ a : F, -a + a = (0 : F) := by
    intro a
    calc
      (-a) + a = a + (-a) := by simpa using (h.add_comm (-a) a)
      _ = 0 := h.add_left_neg a
  letI commRing : CommRing F :=
    CommRing.ofMinimalAxioms (R := F) (add_assoc := h.add_assoc) (zero_add := h.zero_add)
      (neg_add_cancel := h_neg_add_cancel) (mul_assoc := h.mul_assoc) (mul_comm := h.mul_comm)
      (one_mul := h.one_mul) (left_distrib := h.distrib)
  -- Nontriviality follows from `1 ≠ 0`.
  haveI : Nontrivial F := ⟨⟨1, 0, h.one_ne_zero⟩⟩
  -- Every element is either a unit or zero, thanks to the given inverse axiom.
  have h_units : ∀ a : F, IsUnit a ∨ a = 0 := by
    intro a
    by_cases ha : a = 0
    · right; exact ha
    · left
      refine ⟨⟨a, a⁻¹, ?h₁, ?h₂⟩, rfl⟩
      · exact h.mul_inv_cancel ha
      · calc
          a⁻¹ * a = a * a⁻¹ := h.mul_comm _ _
          _ = 1 := h.mul_inv_cancel ha
  -- Turn this into a field structure.
  exact Field.ofIsUnitOrEqZero (R := F) h_units

/-  The axioms in Definition 1.1.5 recover the existence of a mathlib `Field`
structure. -/

example : @recovered_30 = @_root_.field_structure_from_axioms := rfl
#print axioms recovered_30
noncomputable abbrev field_structure_from_axioms := @recovered_30

lemma recovered_31 [Add F] [Mul F] [Zero F] [One F] [Neg F] [Inv F]
    (h : FieldAxioms (F := F)) : Nonempty (Field F) := by
  first
  | exact _root_.field_of_field_axioms
  | solve | apply _root_.field_of_field_axioms <;> assumption

#print axioms recovered_31

theorem recovered_32 :
    (∃ inst : Field F, (by let _ : Field F := inst; exact FieldAxioms (F := F))) ↔
      Nonempty (Field F) := by
  first
  | exact _root_.field_iff_field_axioms
  | solve | apply _root_.field_iff_field_axioms <;> assumption

#print axioms recovered_32

theorem recovered_33 : Nonempty (Field ℚ) := by
  first
  | exact _root_.rationals_field
  | solve | apply _root_.rationals_field <;> assumption

#print axioms recovered_33

theorem recovered_34 : ¬ ∃ x : ℤ, (2 : ℤ) * x = 1 := by
  first
  | exact _root_.two_mul_eq_one_int_absurd
  | solve | apply _root_.two_mul_eq_one_int_absurd <;> assumption

#print axioms recovered_34

theorem recovered_35 : ¬ IsField ℤ := by
  first
  | exact _root_.Int.not_isField
  | solve | apply _root_.Int.not_isField <;> assumption

#print axioms recovered_35
end FieldAxiomsSection

/-  Definition 1.1.7: An ordered field is a field equipped with a strict total
order such that (i) `x < y` implies `x + z < y + z` for all `x y z`, and
(ii) `0 < x` and `0 < y` imply `0 < x * y`. Elements with `0 < x` are positive,
those with `x < 0` are negative, `0 < x ∨ x = 0` are nonnegative, and
`x < 0 ∨ x = 0` are nonpositive. -/

section OrderedFieldTerminology

variable (F : Type u) [Field F] [LT F]

/-  An element is positive if it is greater than zero. -/

def recovered_37 (x : F) : Prop :=
  0 < x

/-  An element is negative if it is less than zero. -/

example : @recovered_37 = @_root_.isPositive := rfl
#print axioms recovered_37
abbrev isPositive := @recovered_37

def recovered_38 (x : F) : Prop :=
  x < 0

/-  An element is nonnegative if it is positive or zero. -/

example : @recovered_38 = @_root_.isNegative := rfl
#print axioms recovered_38
abbrev isNegative := @recovered_38

def recovered_39 (x : F) : Prop :=
  0 < x ∨ x = 0

/-  An element is nonpositive if it is negative or zero. -/

example : @recovered_39 = @_root_.isNonnegative := rfl
#print axioms recovered_39
abbrev isNonnegative := @recovered_39

def recovered_40 (x : F) : Prop :=
  x < 0 ∨ x = 0


example : @recovered_40 = @_root_.isNonpositive := rfl
#print axioms recovered_40
abbrev isNonpositive := @recovered_40
end OrderedFieldTerminology

variable (F : Type u)

/-  Mathlib's ordered ring structure (`Field` together with a linear order and
compatibility axioms) satisfies the ordered-field axioms in Definition 1.1.7. -/

lemma recovered_41 [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] : OrderedFieldAxioms (F := F) := by
  first
  | exact _root_.orderedFieldAxioms_of_isStrictOrderedRing
  | solve | apply _root_.orderedFieldAxioms_of_isStrictOrderedRing <;> assumption

#print axioms recovered_41

theorem recovered_42 [Field F] [LinearOrder F] :
    OrderedFieldAxioms (F := F) ↔ IsStrictOrderedRing F := by
  first
  | exact _root_.orderedField_iff_isStrictOrderedRing
  | solve | apply _root_.orderedField_iff_isStrictOrderedRing <;> assumption

#print axioms recovered_42
section OrderedFieldInequalities

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {x y z w : F}

/-  Proposition 1.1.8: Let `F` be an ordered field and `x y z w ∈ F`.
(i) If `x > 0`, then `-x < 0` (and conversely).
(ii) If `x > 0` and `y < z`, then `x * y < x * z`.
(iii) If `x < 0` and `y < z`, then `x * y > x * z`.
(iv) If `x ≠ 0`, then `x^2 > 0`.
(v) If `0 < x < y`, then `0 < 1 / y < 1 / x`.
(vi) If `0 < x < y`, then `x^2 < y^2`.
(vii) If `x ≤ y` and `z ≤ w`, then `x + z ≤ y + w`. -/

theorem recovered_43 : x > 0 ↔ -x < 0 := by
  first
  | exact _root_.orderedField_neg_of_pos_iff
  | solve | apply _root_.orderedField_neg_of_pos_iff <;> assumption

#print axioms recovered_43

theorem recovered_44 (hx : 0 < x) (hyz : y < z) :
    x * y < x * z := by
  first
  | exact _root_.orderedField_mul_lt_mul_left_of_pos
  | solve | apply _root_.orderedField_mul_lt_mul_left_of_pos <;> assumption

#print axioms recovered_44

theorem recovered_45 (hx : x < 0) (hyz : y < z) :
    x * y > x * z := by
  first
  | exact _root_.orderedField_mul_gt_mul_left_of_neg
  | solve | apply _root_.orderedField_mul_gt_mul_left_of_neg <;> assumption

#print axioms recovered_45

theorem recovered_46 (hx : x ≠ 0) : x ^ 2 > 0 := by
  first
  | exact _root_.orderedField_sq_pos_of_ne_zero
  | solve | apply _root_.orderedField_sq_pos_of_ne_zero <;> assumption

#print axioms recovered_46

theorem recovered_47 (hx : 0 < x) (hxy : x < y) :
    0 < (1 / y) ∧ 1 / y < 1 / x := by
  first
  | exact _root_.orderedField_inv_bounds_of_lt
  | solve | apply _root_.orderedField_inv_bounds_of_lt <;> assumption

#print axioms recovered_47

theorem recovered_48 (hx : 0 < x) (hxy : x < y) :
    x ^ 2 < y ^ 2 := by
  first
  | exact _root_.orderedField_sq_lt_sq_of_pos_of_lt
  | solve | apply _root_.orderedField_sq_lt_sq_of_pos_of_lt <;> assumption

#print axioms recovered_48

theorem recovered_49 (hxy : x ≤ y) (hzw : z ≤ w) :
    x + z ≤ y + w := by
  first
  | exact _root_.orderedField_add_le_add
  | solve | apply _root_.orderedField_add_le_add <;> assumption

#print axioms recovered_49
end OrderedFieldInequalities

/-  Proposition 1.1.9: In an ordered field, if `x * y > 0` then either both
`x` and `y` are positive or both are negative. -/

theorem recovered_50 {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {x y : F}
    (h : x * y > 0) :
    (0 < x ∧ 0 < y) ∨ (x < 0 ∧ y < 0) := by
  first
  | exact _root_.pos_mul_same_sign
  | solve | apply _root_.pos_mul_same_sign <;> assumption

#print axioms recovered_50

theorem recovered_51 : Nonempty (Field ℂ) := by
  first
  | exact _root_.complex_field
  | solve | apply _root_.complex_field <;> assumption

#print axioms recovered_51

lemma recovered_52 [LinearOrder ℂ] [IsStrictOrderedRing ℂ] :
    (0 : ℂ) < (Complex.I : ℂ) ^ 2 := by
  first
  | exact _root_.complex_I_square_pos
  | solve | apply _root_.complex_I_square_pos <;> assumption

#print axioms recovered_52

theorem recovered_53 :
    ¬ ∃ _ : LinearOrder ℂ, IsStrictOrderedRing ℂ := by
  first
  | exact _root_.complex_not_linearOrderedField
  | solve | apply _root_.complex_not_linearOrderedField <;> assumption

#print axioms recovered_53

theorem recovered_54 {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F]
    (lub : ∀ {E : Set F}, E.Nonempty → BddAbove E → ∃ b₀, IsLUB E b₀)
    {A : Set F} (hA : A.Nonempty) (hB : BddBelow A) :
    ∃ infA, IsGLB A infA := by
  first
  | exact _root_.infimum_exists_of_bddBelow
  | solve | apply _root_.infimum_exists_of_bddBelow <;> assumption

#print axioms recovered_54
end Section01
end Chap01



end Recovery_F_207eade1ac781099bc166d4f
