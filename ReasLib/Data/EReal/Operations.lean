/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Xuran Sun, Zaiwen Wen, Yifan Bai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.EReal.Inv
public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import ReasLib.Data.Real.Positive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Arithmetic of extended real numbers

The arithmetic conventions describe addition, subtraction, and
multiplication at the two infinities. The file proves distributivity
under hypotheses excluding sums of opposite infinities, and cancellation
identities involving finite real terms. It also defines an addition that
assigns `⊤` to either sum of opposite infinities.

Functions into `]-∞, +∞]` form an additive commutative monoid under
pointwise addition. The module provides finite and separable sum
evaluation formulas, positive-real scaling, and a strict upper bound
for a convex combination from a strict bound on one of its terms.
The other term must satisfy the same upper bound weakly.

The module also defines `EReal.concaveAdd` by negating both arguments,
adding them, and negating the result. Negative infinity is absorbing
for this operation when the other argument is below positive infinity.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 4,
  for extended-real arithmetic.
* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone
  Operator Theory in Hilbert Spaces* (2017), Chapters 1, 8, and 9,
  for arithmetic on values and functions.
* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 12,
  for the finite-term cancellation identities in the duality application.
-/

@[expose] public section

/-- For non-bottom `a` and `b` and non-top `c`, `c = a + b` is equivalent to `a = c - b`. -/
public lemma eq_add_iff_left_eq_sub_of_ne_bot
    {a b c : EReal} (ha_ne_bot : a ≠ ⊥) (hb_ne_bot : b ≠ ⊥) (hc_ne_top : c ≠ ⊤) :
    c = a + b ↔ a = c - b := by
  constructor
  · intro hEq
    refine le_antisymm ?_ ?_
    · exact
        (EReal.le_sub_iff_add_le (a := a) (b := b) (c := c)
          (.inl hb_ne_bot) (.inr hc_ne_top)).2 hEq.ge
    · exact
        (EReal.sub_le_iff_le_add (a := c) (b := b) (c := a)
          (.inl hb_ne_bot) (.inr ha_ne_bot)).2 hEq.le
  · intro hEq
    refine le_antisymm ?_ ?_
    · exact
        (EReal.sub_le_iff_le_add (a := c) (b := b) (c := a)
          (.inl hb_ne_bot) (.inr ha_ne_bot)).1 hEq.ge
    · exact
        (EReal.add_le_of_le_sub (a := a) (b := c) (c := b) hEq.le)


/-- A sum of extended reals is forbidden when its two arguments are opposite infinities:
`⊤ + ⊥` (that is, `⊤ - ⊤`) or `⊥ + ⊤`. -/
def ERealForbiddenSum (a b : EReal) : Prop :=
  (a = ⊤ ∧ b = ⊥) ∨ (a = ⊥ ∧ b = ⊤)

namespace EReal

/-- The extended-real endpoint conventions for addition and subtraction, multiplication
by either infinity according to the sign of the other factor, zero products with infinities,
negation of bottom, and the infimum and supremum of the empty set. -/
def ArithmeticConventions : Prop :=
  (∀ α : EReal, ⊥ < α → α + ⊤ = ⊤ ∧ ⊤ + α = ⊤) ∧
    (∀ α : EReal, α < ⊤ → α - ⊤ = ⊥ ∧ ⊥ + α = ⊥) ∧
    (∀ α : EReal, 0 < α → α * ⊤ = ⊤ ∧ ⊤ * α = ⊤) ∧
    (∀ α : EReal, 0 < α → α * ⊥ = ⊥ ∧ ⊥ * α = ⊥) ∧
    (∀ α : EReal, α < 0 → α * ⊤ = ⊥ ∧ ⊤ * α = ⊥) ∧
    (∀ α : EReal, α < 0 → α * ⊥ = ⊤ ∧ ⊥ * α = ⊤) ∧
    (0 * (⊤ : EReal) = 0 ∧ (⊤ : EReal) * 0 = 0 ∧ 0 * (⊥ : EReal) = 0 ∧
        (⊥ : EReal) * 0 = 0) ∧
    (-(⊥ : EReal) = ⊤) ∧
    (sInf (∅ : Set EReal) = (⊤ : EReal) ∧ sSup (∅ : Set EReal) = (⊥ : EReal))

/-- Negating both arguments preserves the forbidden-sum condition. -/
lemma forbiddenSum_neg_iff {a b : EReal} :
    ERealForbiddenSum (-a) (-b) ↔ ERealForbiddenSum a b := by
  constructor
  · intro h
    rcases h with h | h
    · rcases h with ⟨ha, hb⟩
      have ha' : a = ⊥ := (EReal.neg_eq_top_iff).1 ha
      have hb' : b = ⊤ := (EReal.neg_eq_bot_iff).1 hb
      exact Or.inr ⟨ha', hb'⟩
    · rcases h with ⟨ha, hb⟩
      have ha' : a = ⊤ := (EReal.neg_eq_bot_iff).1 ha
      have hb' : b = ⊥ := (EReal.neg_eq_top_iff).1 hb
      exact Or.inl ⟨ha', hb'⟩
  · intro h
    rcases h with h | h
    · rcases h with ⟨ha, hb⟩
      simp [ERealForbiddenSum, ha, hb]
    · rcases h with ⟨ha, hb⟩
      simp [ERealForbiddenSum, ha, hb]

/-- If the sum of `a` and `b` is allowed by `ERealForbiddenSum`, then
`a ≠ ⊥ ∨ b ≠ ⊤` and `a ≠ ⊤ ∨ b ≠ ⊥`. -/
lemma neg_add_conditions_of_not_forbiddenSum {a b : EReal} (h : ¬ ERealForbiddenSum a b) :
    (a ≠ ⊥ ∨ b ≠ ⊤) ∧ (a ≠ ⊤ ∨ b ≠ ⊥) := by
  constructor
  · by_cases ha : a = ⊥
    · right
      intro hb
      apply h
      exact Or.inr ⟨ha, hb⟩
    · left
      exact ha
  · by_cases ha : a = ⊤
    · right
      intro hb
      apply h
      exact Or.inl ⟨ha, hb⟩
    · left
      exact ha

/-- Left multiplication by `⊤` distributes when the two products do not form a forbidden sum. -/
lemma top_mul_add_of_not_forbiddenSum {x1 x2 : EReal}
    (h : ¬ ERealForbiddenSum ((⊤ : EReal) * x1) ((⊤ : EReal) * x2)) :
    (⊤ : EReal) * (x1 + x2) = (⊤ : EReal) * x1 + (⊤ : EReal) * x2 := by
  cases x1 using EReal.rec <;> cases x2 using EReal.rec
  case bot.bot => simp
  case bot.coe b =>
    rcases lt_trichotomy b 0 with hb | rfl | hb
    · simp [top_mul_coe_of_neg hb]
    · simp
    · exact (h (by simp [ERealForbiddenSum, top_mul_coe_of_pos hb])).elim
  case bot.top => simp
  case coe.bot a =>
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · simp [top_mul_coe_of_neg ha]
    · simp
    · exact (h (by simp [ERealForbiddenSum, top_mul_coe_of_pos ha])).elim
  case coe.coe a b =>
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · rcases lt_trichotomy b 0 with hb | rfl | hb
      · have hsum : a + b < 0 := add_neg ha hb
        simp [← EReal.coe_add, top_mul_coe_of_neg, ha, hb, hsum]
      · simp
      · exact (h (by simp [ERealForbiddenSum, top_mul_coe_of_neg ha, top_mul_coe_of_pos hb])).elim
    · simp
    · rcases lt_trichotomy b 0 with hb | rfl | hb
      · exact (h (by simp [ERealForbiddenSum, top_mul_coe_of_pos ha, top_mul_coe_of_neg hb])).elim
      · simp
      · have hsum : 0 < a + b := add_pos ha hb
        simp [← EReal.coe_add, top_mul_coe_of_pos, ha, hb, hsum]
  case coe.top a =>
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · exact (h (by simp [ERealForbiddenSum, top_mul_coe_of_neg ha])).elim
    · simp
    · simp [top_mul_coe_of_pos ha]
  case top.bot => simp
  case top.coe b =>
    rcases lt_trichotomy b 0 with hb | rfl | hb
    · exact (h (by simp [ERealForbiddenSum, top_mul_coe_of_neg hb])).elim
    · simp
    · simp [top_mul_coe_of_pos hb]
  case top.top => simp

/-- Left distributivity for multiplication by `⊥` under a non-forbidden sum. -/
lemma bot_mul_add_of_not_forbiddenSum {x1 x2 : EReal}
    (h : ¬ ERealForbiddenSum ((⊥ : EReal) * x1) ((⊥ : EReal) * x2)) :
    (⊥ : EReal) * (x1 + x2) = (⊥ : EReal) * x1 + (⊥ : EReal) * x2 := by
  have hneg : ¬ ERealForbiddenSum (-((⊤ : EReal) * x1)) (-((⊤ : EReal) * x2)) := by
    simpa only [← EReal.neg_mul, EReal.neg_top] using h
  have htop : ¬ ERealForbiddenSum ((⊤ : EReal) * x1) ((⊤ : EReal) * x2) :=
    fun hforb => hneg (forbiddenSum_neg_iff.mpr hforb)
  have hdisj := neg_add_conditions_of_not_forbiddenSum htop
  simp only [← EReal.neg_top, EReal.neg_mul, top_mul_add_of_not_forbiddenSum htop,
    EReal.neg_add hdisj.1 hdisj.2, sub_eq_add_neg]

end EReal
/-- Left distributivity under a non-forbidden sum. -/
lemma ereal_mul_add_of_no_forbidden {α x1 x2 : EReal}
    (hα : ¬ ERealForbiddenSum (α * x1) (α * x2)) :
    α * (x1 + x2) = α * x1 + α * x2 := by
  cases α using EReal.rec
  · exact EReal.bot_mul_add_of_not_forbiddenSum hα
  · rename_i a
    by_cases ha : 0 ≤ a
    · exact EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr ha)
        (EReal.coe_ne_top a) x1 x2
    · let b : ℝ := -a
      have hb : 0 ≤ (b : EReal) := EReal.coe_nonneg.mpr (neg_nonneg.mpr (le_of_not_ge ha))
      have hab : (a : EReal) = -(b : EReal) := by simp [b]
      rw [hab] at hα ⊢
      simp only [EReal.neg_mul] at hα ⊢
      have hguard : ¬ ERealForbiddenSum ((b : EReal) * x1) ((b : EReal) * x2) :=
        fun hforb => hα (EReal.forbiddenSum_neg_iff.mpr hforb)
      have hdisj := EReal.neg_add_conditions_of_not_forbiddenSum hguard
      rw [EReal.left_distrib_of_nonneg_of_ne_top hb (EReal.coe_ne_top b),
        EReal.neg_add hdisj.1 hdisj.2, sub_eq_add_neg]
  · exact EReal.top_mul_add_of_not_forbiddenSum hα

/-- Addition and multiplication of extended reals are commutative and associative,
and left multiplication distributes over addition under the stated forbidden-sum guards. -/
lemma EReal.arithmetic_laws_of_not_forbiddenSum {x1 x2 x3 α : EReal}
    (_h12 : ¬ ERealForbiddenSum x1 x2)
    (_h23 : ¬ ERealForbiddenSum x2 x3)
    (_h123 : ¬ ERealForbiddenSum (x1 + x2) x3)
    (_h123' : ¬ ERealForbiddenSum x1 (x2 + x3))
    (hα : ¬ ERealForbiddenSum (α * x1) (α * x2)) :
    x1 + x2 = x2 + x1 ∧ (x1 + x2) + x3 = x1 + (x2 + x3) ∧
      x1 * x2 = x2 * x1 ∧ (x1 * x2) * x3 = x1 * (x2 * x3) ∧
      α * (x1 + x2) = α * x1 + α * x2 := by
  exact ⟨add_comm _ _, add_assoc _ _ _, mul_comm _ _, mul_assoc _ _ _,
    ereal_mul_add_of_no_forbidden hα⟩

end

universe u

namespace EReal

noncomputable section

variable {X : Type u}

/-- Addition on `EReal` that assigns both indeterminate top-bottom sums the value `⊤`. -/
public def sumWithTopBotAsTop : EReal → EReal → EReal
  | ⊤, ⊥ => ⊤
  | ⊥, ⊤ => ⊤
  | x, y => x + y

/-- Pointwise addition of two `EReal`-valued functions using `sumWithTopBotAsTop`. -/
public abbrev pointwiseSum (f g : X → EReal) : X → EReal :=
  fun x ↦ sumWithTopBotAsTop (f x) (g x)

/-- Evaluation of `pointwiseSum` at a point. -/
@[simp] public theorem pointwiseSum_apply (f g : X → EReal) (x : X) :
    pointwiseSum f g x = sumWithTopBotAsTop (f x) (g x) :=
  rfl

/-- The custom sum is a real value exactly when both operands are real values. -/
public theorem exists_real_eq_sumWithTopBotAsTop_iff {a b : EReal} :
    (∃ r : ℝ, sumWithTopBotAsTop a b = (r : EReal)) ↔
      (∃ s : ℝ, a = (s : EReal)) ∧ ∃ t : ℝ, b = (t : EReal) := by
  cases a <;> cases b
  case bot.bot =>
    change (∃ r : ℝ, (⊥ : EReal) = (r : EReal)) ↔
      (∃ s : ℝ, (⊥ : EReal) = (s : EReal)) ∧ ∃ t : ℝ, (⊥ : EReal) = (t : EReal)
    simp
  case bot.coe b =>
    change (∃ r : ℝ, (⊥ : EReal) = (r : EReal)) ↔
      (∃ s : ℝ, (⊥ : EReal) = (s : EReal)) ∧ ∃ t : ℝ, (b : EReal) = (t : EReal)
    simp
  case bot.top =>
    change (∃ r : ℝ, (⊤ : EReal) = (r : EReal)) ↔
      (∃ s : ℝ, (⊥ : EReal) = (s : EReal)) ∧ ∃ t : ℝ, (⊤ : EReal) = (t : EReal)
    simp
  case coe.bot a =>
    change (∃ r : ℝ, (⊥ : EReal) = (r : EReal)) ↔
      (∃ s : ℝ, (a : EReal) = (s : EReal)) ∧ ∃ t : ℝ, (⊥ : EReal) = (t : EReal)
    simp
  case coe.coe a b =>
    change (∃ r : ℝ, (a : EReal) + (b : EReal) = (r : EReal)) ↔
      (∃ s : ℝ, (a : EReal) = (s : EReal)) ∧ ∃ t : ℝ, (b : EReal) = (t : EReal)
    constructor
    · intro _
      exact ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    · intro _
      refine ⟨a + b, ?_⟩
      exact (EReal.coe_add a b).symm
  case coe.top a =>
    change (∃ r : ℝ, (⊤ : EReal) = (r : EReal)) ↔
      (∃ s : ℝ, (a : EReal) = (s : EReal)) ∧ ∃ t : ℝ, (⊤ : EReal) = (t : EReal)
    simp
  case top.bot =>
    change (∃ r : ℝ, (⊤ : EReal) = (r : EReal)) ↔
      (∃ s : ℝ, (⊤ : EReal) = (s : EReal)) ∧ ∃ t : ℝ, (⊥ : EReal) = (t : EReal)
    simp
  case top.coe b =>
    change (∃ r : ℝ, (⊤ : EReal) = (r : EReal)) ↔
      (∃ s : ℝ, (⊤ : EReal) = (s : EReal)) ∧ ∃ t : ℝ, (b : EReal) = (t : EReal)
    simp
  case top.top =>
    change (∃ r : ℝ, (⊤ : EReal) = (r : EReal)) ↔
      (∃ s : ℝ, (⊤ : EReal) = (s : EReal)) ∧ ∃ t : ℝ, (⊤ : EReal) = (t : EReal)
    simp

end

end EReal

/-- A nonnegative sum gives a lower bound on the second term. -/
public lemma EReal.neg_le_of_add_nonneg_of_ne_bot {a b : EReal}
    (ha : a ≠ (⊥ : EReal)) (hb : b ≠ (⊥ : EReal))
    (h : (0 : EReal) ≤ a + b) : -a ≤ b := by
  cases ha' : a using EReal.rec with
  | bot =>
      exact (ha (by simp [ha'])).elim
  | top =>
      simp [EReal.neg_top]
  | coe r =>
      cases hb' : b using EReal.rec with
      | bot =>
          exact (hb (by simp [hb'])).elim
      | top =>
          simp
      | coe s =>
          have h' :
              (0 : EReal) ≤ ((r : Real) : EReal) + ((s : Real) : EReal) := by
            simpa [ha', hb'] using h
          have h'' :
              (0 : EReal) ≤ ((r + s : Real) : EReal) := by
            simpa [EReal.coe_add] using h'
          have hreal : (0 : Real) ≤ r + s := (EReal.coe_le_coe_iff).1 h''
          have hreal' : (-r : Real) ≤ s := by linarith
          have hE : ((-r : Real) : EReal) ≤ ((s : Real) : EReal) :=
            (EReal.coe_le_coe_iff).2 hreal'
          have hE' : -((r : Real) : EReal) ≤ ((s : Real) : EReal) := by
            simpa [EReal.coe_neg] using hE
          simpa [ha', hb'] using hE'

namespace ERealFunction

/-- Multiplying a `]-∞,+∞]`-value by a positive real again yields a `]-∞,+∞]`-value. -/
-- Proof sketch: use `EReal.mul_ne_bot` for the product `(ξ : EReal) * x`, combining that real
-- coercions are neither `⊥` nor `⊤`, that `x` is not `⊥` by membership in `Set.Ioi ⊥`, and that a
-- positive real is nonnegative.
public theorem adjoint_mul_mem_Ioi_bot (ξ : ℝ) (hξ : 0 < ξ) (x : Set.Ioi (⊥ : EReal)) :
    (⊥ : EReal) < (ξ : EReal) * (x : EReal) := by
  -- Turn the membership goal into the statement that the product is not `⊥`.
  rw [bot_lt_iff_ne_bot]
  -- Apply the characterization of when a product in `EReal` avoids the value `⊥`.
  exact (EReal.mul_ne_bot _ _).2
    ⟨Or.inl (EReal.coe_ne_bot ξ), Or.inr x.property.ne', Or.inl (EReal.coe_ne_top ξ),
      Or.inl (EReal.coe_nonneg.2 hξ.le)⟩

@[expose] public section

variable {H : Type u}

/-- The pointwise sum of two `]-∞,+∞]`-valued functions. -/
noncomputable def pointwiseAdd (f g : H → Set.Ioi (⊥ : EReal)) : H → Set.Ioi (⊥ : EReal) :=
  fun x ↦
    ⟨(f x : EReal) + (g x : EReal),
      EReal.bot_lt_add_iff.2 ⟨(f x).property, (g x).property⟩⟩

/-- Coercing the pointwise sum back to `EReal` recovers ordinary pointwise addition. -/
-- Proof sketch: unfold `pointwiseAdd`; the subtype coercion forgets only the proof that the sum
-- stays in `]-∞,+∞]`.
@[simp] theorem pointwiseAdd_apply (f g : H → Set.Ioi (⊥ : EReal)) (x : H) :
    (pointwiseAdd f g x : EReal) = (f x : EReal) + (g x : EReal) := by
  -- Unfold the subtype-valued definition to expose ordinary extended-real addition.
  rfl

/-- Functions into `]-∞,+∞]` form an additive commutative monoid under pointwise
addition with constant zero. -/
noncomputable instance instAddCommMonoidIoiBotFun : AddCommMonoid (H → Set.Ioi (⊥ : EReal)) where
  zero := fun _ ↦ ⟨0, EReal.bot_lt_zero⟩
  add := pointwiseAdd
  add_assoc f g h := by
    funext x
    apply Subtype.ext
    change ((f x : EReal) + (g x : EReal)) + (h x : EReal) =
      (f x : EReal) + ((g x : EReal) + (h x : EReal))
    exact add_assoc _ _ _
  zero_add f := by
    funext x
    apply Subtype.ext
    change (0 : EReal) + (f x : EReal) = (f x : EReal)
    simp
  add_zero f := by
    funext x
    apply Subtype.ext
    change (f x : EReal) + (0 : EReal) = (f x : EReal)
    simp
  nsmul := @nsmulRec _ ⟨fun _ ↦ ⟨0, EReal.bot_lt_zero⟩⟩ ⟨pointwiseAdd⟩
  nsmul_zero := by
    intro f
    rfl
  nsmul_succ := by
    intro n f
    rfl
  add_comm f g := by
    funext x
    apply Subtype.ext
    change (f x : EReal) + (g x : EReal) = (g x : EReal) + (f x : EReal)
    exact add_comm _ _

/-- Coercing the additive identity of `]-∞,+∞]`-valued functions to `EReal` recovers the constant
zero function. -/
@[simp] theorem zero_apply (x : H) :
    ((0 : H → Set.Ioi (⊥ : EReal)) x : EReal) = 0 :=
  rfl

/-- Coercing `f + g` to `EReal` recovers ordinary pointwise addition. -/
@[simp] theorem add_apply
    (f g : H → Set.Ioi (⊥ : EReal)) (x : H) :
    ((f + g) x : EReal) = (f x : EReal) + (g x : EReal) :=
  rfl

/-- Coercing a finite pointwise sum of `]-∞,+∞]`-valued functions to `EReal` recovers the ordinary
finite sum of the coerced values. -/
@[simp] theorem sum_apply {ι : Type v} (s : Finset ι)
    (f : ι → H → Set.Ioi (⊥ : EReal)) (x : H) :
    ((∑ i ∈ s, f i) x : EReal) = ∑ i ∈ s, (f i x : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert i s hi ih =>
      simp [Finset.sum_insert, hi, ih, add_apply]

/-- The separable sum of two functions on the binary product evaluates to the sum of
their values on the two coordinates. -/
@[simp] theorem separableSum_apply
    (f g : H → Set.Ioi (⊥ : EReal)) (p : H × H) :
    (pointwiseAdd (f ∘ Prod.fst) (g ∘ Prod.snd) p : EReal) = (f p.1 : EReal) + (g p.2 : EReal) := rfl

/-- Positive-real scaling defines a multiplicative action on `]-∞,+∞]`. -/
noncomputable instance instMulActionPosReal : MulAction PosReal (Set.Ioi (⊥ : EReal)) where
  smul a x := ⟨(a : EReal) * (x : EReal), adjoint_mul_mem_Ioi_bot (a : ℝ) a.2 x⟩
  one_smul x := by
    apply Subtype.ext
    change (((1 : PosReal) : ℝ) : EReal) * (x : EReal) = (x : EReal)
    rw [PosReal.coe_one, EReal.coe_one, one_mul]
  mul_smul a b x := by
    apply Subtype.ext
    change (((a * b : PosReal) : ℝ) : EReal) * (x : EReal) =
      (a : EReal) * ((b : EReal) * (x : EReal))
    have hab : ((a * b : PosReal) : ℝ) = (a : ℝ) * (b : ℝ) := Positive.val_mul a b
    rw [hab, EReal.coe_mul, mul_assoc]

/-- Coercing the positive-real action on `]-∞,+∞]` back to `EReal` recovers ordinary
multiplication by the positive scalar. -/
@[simp] theorem posReal_smul_value_apply (a : PosReal) (x : Set.Ioi (⊥ : EReal)) :
    ((a • x : Set.Ioi (⊥ : EReal)) : EReal) = (a : EReal) * (x : EReal) :=
  rfl

/-- Coercing the pointwise positive scaling `a • f` back to `EReal` recovers ordinary pointwise
multiplication by `a`. -/
@[simp] theorem posReal_smul_apply (a : PosReal) (f : H → Set.Ioi (⊥ : EReal)) (x : H) :
    ((a • f) x : EReal) = (a : EReal) * (f x : EReal) := by
  rw [Pi.smul_apply, posReal_smul_value_apply]

end

end ERealFunction

/-- Negating `a - r` with a finite real term `r` gives `r - a`. -/
public lemma ereal_neg_sub_real (a : EReal) (r : ℝ) :
    -(a - (r : EReal)) = ((r : EReal) - a) := by
  -- The real term is finite, so `EReal.neg_sub` applies without mixed infinite cases.
  have hneg : -(a - (r : EReal)) = -a + (r : EReal) := by
    exact EReal.neg_sub (Or.inr (by simp)) (Or.inr (by simp))
  simpa [sub_eq_add_neg, add_comm] using hneg

/-- Negating `r - a` with a finite real term `r` gives `a - r`. -/
public lemma ereal_neg_real_sub (a : EReal) (r : ℝ) :
    -(((r : EReal)) - a) = a - (r : EReal) := by
  -- The finite left term keeps the negated subtraction in the stable `a - r` normal form.
  rw [EReal.neg_sub] <;> simp [sub_eq_add_neg, add_comm]

/-- The extended-real expression
`a + (r + (-r - b))` collapses to `a - b`. -/
public lemma ereal_add_real_cancel_sub (a b : EReal) (r : ℝ) :
    a + ((r : EReal) + (-((r : EReal)) - b)) = a - b := by
  -- This packages the exact cancellation shape produced by the dual-objective rewrite.
  have hzero : ((r : EReal) + -((r : EReal))) = 0 := by
    rw [← EReal.coe_neg, ← EReal.coe_add]
    norm_num
  calc
    a + ((r : EReal) + (-((r : EReal)) - b)) =
        a + ((((r : EReal)) + -((r : EReal))) + -b) := by
          rw [sub_eq_add_neg, add_assoc]
    _ = a + (0 + -b) := by
          rw [hzero]
    _ = a - b := by
          rw [zero_add, sub_eq_add_neg]

/-- The extended-real expression
`(a - r) + (b + r)` collapses to `a + b`. -/
public lemma ereal_sub_real_add_real_cancel (a b : EReal) (r : ℝ) :
    (a - ((r : EReal))) + (b + ((r : EReal))) = a + b := by
  -- This records the pairing cancellation after rewriting through the adjoint identity.
  have hzero : (-((r : EReal)) + ((r : EReal))) = 0 := by
    rw [← EReal.coe_neg, ← EReal.coe_add]
    norm_num
  have hinner :
      -((r : EReal)) + (b + ((r : EReal))) =
        b + (-((r : EReal)) + ((r : EReal))) := by
    calc
      -((r : EReal)) + (b + ((r : EReal))) =
          (-((r : EReal)) + b) + ((r : EReal)) := by
            rw [add_assoc]
      _ = (b + -((r : EReal))) + ((r : EReal)) := by
            rw [add_comm (-((r : EReal))) b]
      _ = b + (-((r : EReal)) + ((r : EReal))) := by
            rw [← add_assoc]
  calc
    (a - ((r : EReal))) + (b + ((r : EReal))) =
        a + (-((r : EReal)) + (b + ((r : EReal)))) := by
          rw [sub_eq_add_neg, add_assoc]
    _ = a + (b + (-((r : EReal)) + ((r : EReal)))) := by
          simpa using congrArg (fun t : EReal ↦ a + t) hinner
    _ = a + (b + 0) := by
          rw [hzero]
    _ = a + b := by
          rw [add_zero]

namespace EReal

/-- A strict convex combination of two extended reals above bottom is below a real threshold
if the first endpoint is at most the threshold and the second is strictly below it. -/
public theorem convexCombination_lt_coe {a b : Set.Ioi (⊥ : EReal)} {α r : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ha : (a : EReal) ≤ r) (hb : (b : EReal) < r) :
    (α : EReal) * (a : EReal) + (1 - α : EReal) * (b : EReal) < (r : EReal) := by
  -- Both endpoints are finite, so the comparison reduces to real arithmetic.
  have haReal : (↑(a : EReal).toReal : EReal) = a :=
    coe_toReal (ha.trans_lt (coe_lt_top r)).ne (ne_of_gt a.property)
  have hbReal : (↑(b : EReal).toReal : EReal) = b :=
    coe_toReal (hb.trans (coe_lt_top r)).ne (ne_of_gt b.property)
  have ha' : (a : EReal).toReal ≤ r := EReal.coe_le_coe_iff.mp (haReal.trans_le ha)
  have hb' : (b : EReal).toReal < r := EReal.coe_lt_coe_iff.mp (hbReal.trans_lt hb)
  have hweighted : α * (a : EReal).toReal + (1 - α) * (b : EReal).toReal < r := by
    calc
      _ < α * r + (1 - α) * r :=
        add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left ha' hα0.le)
          (mul_lt_mul_of_pos_left hb' (_root_.sub_pos.mpr hα1))
      _ = r := by rw [← add_mul, add_sub_cancel, one_mul]
  simpa only [coe_add, coe_mul, coe_sub, coe_one, haReal, hbReal] using
    (EReal.coe_lt_coe_iff.mpr hweighted)

end EReal

@[expose] public section

namespace EReal

/-- Extended-real addition in the concave convention, in which positive infinity
is absorbing, including when the other summand is negative infinity. -/
noncomputable def concaveAdd (a b : EReal) : EReal := -((-a) + (-b))

/-- Concave addition is ordinary addition on the negated operands with the result negated. -/
@[simp] theorem concaveAdd_eq_neg_add (a b : EReal) :
    concaveAdd a b = -((-a) + (-b)) := rfl

/-- Concave extended-real addition with a left `-∞` input is `-∞` provided the other input
is not `+∞`. -/
lemma concaveAdd_bot_left_of_ne_top (b : EReal) (hb : b ≠ (⊤ : EReal)) :
    concaveAdd (⊥ : EReal) b = (⊥ : EReal) := by
  cases hb' : b with
  | bot => simp [concaveAdd]
  | top => exact (hb hb').elim
  | coe r => simp [concaveAdd]

/-- The symmetric right-absorbing form of concave extended-real addition. -/
lemma concaveAdd_bot_right_of_ne_top (a : EReal) (ha : a ≠ (⊤ : EReal)) :
    concaveAdd a (⊥ : EReal) = (⊥ : EReal) := by
  simpa [concaveAdd, add_comm] using
    concaveAdd_bot_left_of_ne_top a ha

end EReal
