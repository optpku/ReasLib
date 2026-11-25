module

public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.EReal.Inv
import Mathlib.Tactic.Linarith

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

/-- Disjunctions needed to apply `EReal.neg_add` from a non-forbidden sum. -/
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
