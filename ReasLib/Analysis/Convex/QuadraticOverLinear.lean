/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.EReal.Basic
public import Mathlib.Tactic.NormNum
public import ReasLib.Analysis.Convex.SupportFunction.ExtendedReal
public import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The quadratic-over-linear function

The extended-real quadratic perspective is `s² / t` for `t > 0`,
zero at the origin, and positive infinity elsewhere. In the coordinate
normalization `ξ₁² / (2 ξ₀)` it is the support function of the hypograph
`η₀ + η₁² / 2 ≤ 0`. This representation gives convexity.

The function is continuous at its nonzero finite points and lower
semicontinuous at the origin. At the origin, limits along rays with
positive denominator are zero, while parabolic approaches can give any
strictly positive limit and thus show discontinuity.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 10.
-/

@[expose] public section

public noncomputable section

/-- The extended-real quadratic-over-linear function equals `s² / t` when `t > 0`,
is zero at the origin, and is `⊤` elsewhere. -/
public def quadratic_over_linear : ℝ × ℝ → EReal :=
  fun p ↦
    if 0 < p.2 then
      ((p.1 ^ (2 : ℕ) / p.2 : ℝ) : EReal)
    else if p.1 = 0 ∧ p.2 = 0 then
      0
    else
      ⊤

/-- Evaluating the quadratic-over-linear function gives its defining piecewise formula. -/
@[simp] public theorem quadratic_over_linear_apply (s t : ℝ) :
    quadratic_over_linear (s, t) =
      if 0 < t then
        ((s ^ (2 : ℕ) / t : ℝ) : EReal)
      else if s = 0 ∧ t = 0 then
        0
      else
        ⊤ := by
  rw [quadratic_over_linear]

/-- The quadratic-over-linear function equals its defining piecewise expression. -/
@[simp] public theorem quadratic_over_linear_def :
    (quadratic_over_linear : ℝ × ℝ → EReal) =
      fun p ↦
        if 0 < p.2 then
          ((p.1 ^ (2 : ℕ) / p.2 : ℝ) : EReal)
        else if p.1 = 0 ∧ p.2 = 0 then
          0
        else
          ⊤ := by
  rfl

/-- On the half-plane `t > 0`, the quadratic-over-linear function agrees with its finite
quadratic branch. -/
public theorem quadratic_over_linear_of_pos {s t : ℝ} (ht : 0 < t) :
    quadratic_over_linear (s, t) = ((s ^ (2 : ℕ) / t : ℝ) : EReal) := by
  rw [quadratic_over_linear, ite_eq_left ht]

/-- At the origin, the quadratic-over-linear function takes the value `0`. -/
@[simp] public theorem quadratic_over_linear_zero_zero :
    quadratic_over_linear (0, 0) = 0 := by
  rw [quadratic_over_linear, ite_eq_right (by norm_num : ¬ 0 < (0 : ℝ)), ite_eq_left ⟨rfl, rfl⟩]

/-- When `t ≤ 0` and `(s, t)` is not the origin, the quadratic-over-linear function
takes the value `⊤`. -/
public theorem quadratic_over_linear_of_nonpos_of_ne_origin {s t : ℝ} (ht : t ≤ 0)
    (hst : (s, t) ≠ (0, 0)) :
    quadratic_over_linear (s, t) = ⊤ := by
  have hst' : ¬ (s = 0 ∧ t = 0) := by
    rintro ⟨rfl, rfl⟩
    exact hst rfl
  rw [quadratic_over_linear, ite_eq_right (not_lt_of_ge ht), ite_eq_right hst']

/-- The quadratic-over-linear function never takes the value `⊥`. -/
public theorem quadratic_over_linear_ne_bot (s t : ℝ) : quadratic_over_linear (s, t) ≠ ⊥ := by
  -- Unfold the piecewise definition and check each branch directly.
  by_cases ht : 0 < t
  · rw [quadratic_over_linear_of_pos ht]
    exact EReal.coe_ne_bot _
  · by_cases hzero : s = 0 ∧ t = 0
    · simp [quadratic_over_linear, ht, hzero]
    · simp [quadratic_over_linear, ht, hzero]

/-- The extended-real quadratic-over-linear function on two coordinates equals
`ξ₁² / (2 * ξ₀)` for `ξ₀ > 0`, is zero at the origin, and is `⊤` elsewhere. -/
noncomputable def quadraticOverLinearEReal (ξ : Fin 2 → Real) : EReal :=
  if ξ 0 > 0 then ((ξ 1) ^ 2 / (2 * ξ 0) : Real)
  else if ξ 0 = 0 ∧ ξ 1 = 0 then (0 : EReal)
  else (⊤ : EReal)

/-- The coordinate quadratic quotient is the pair perspective at numerator coordinate
`ξ 1` and denominator `2 * ξ 0`. -/
theorem quadraticOverLinearEReal_eq_quadratic_over_linear (ξ : Fin 2 → ℝ) :
    quadraticOverLinearEReal ξ = quadratic_over_linear (ξ 1, 2 * ξ 0) := by
  rw [quadratic_over_linear_apply, quadraticOverLinearEReal]
  have hpos : (0 < 2 * ξ 0) ↔ 0 < ξ 0 :=
    mul_pos_iff_of_pos_left (show (0 : ℝ) < 2 by norm_num)
  have hzero : (ξ 1 = 0 ∧ 2 * ξ 0 = 0) ↔ (ξ 0 = 0 ∧ ξ 1 = 0) := by
    simp [mul_eq_zero, and_comm]
  simp only [hpos, hzero]

/-- The hypograph of the negative half-square, given by `η₀ + η₁² / 2 ≤ 0`. -/
def quadraticOverLinearSupportSet : Set (Fin 2 → Real) :=
  {η | η 0 + η 1 ^ 2 / 2 ≤ 0}

/-- The set of dot products `⟪ξ,η⟫` with `η ∈ quadraticOverLinearSupportSet`, seen in `EReal`. -/
def quadraticOverLinearSupportValues (ξ : Fin 2 → Real) : Set EReal :=
  {z : EReal | ∃ η ∈ quadraticOverLinearSupportSet, z = ((dotProduct ξ η : Real) : EReal)}

/-- The quadratic-over-linear function is nonnegative everywhere (as an `EReal`-valued map). -/
lemma zero_le_quadraticOverLinearFin2 (ξ : Fin 2 → Real) :
    (0 : EReal) ≤ quadraticOverLinearEReal ξ := by
  by_cases hpos : ξ 0 > 0
  · have hden : 0 < 2 * ξ 0 := by nlinarith
    have : 0 ≤ (ξ 1) ^ 2 / (2 * ξ 0) := by
      exact div_nonneg (sq_nonneg (ξ 1)) (le_of_lt hden)
    simpa [quadraticOverLinearEReal, hpos] using (EReal.coe_nonneg.2 this)
  · by_cases hzero : ξ 0 = 0 ∧ ξ 1 = 0
    · simp [quadraticOverLinearEReal, hzero]
    · simp [quadraticOverLinearEReal, hpos, hzero]

/-- A completing-the-square bound for a concave quadratic. -/
private lemma concave_quadratic_bound {a b t : Real} (ha : 0 < a) :
    (- (a / 2) * t ^ 2 + b * t) ≤ b ^ 2 / (2 * a) := by
  have hden : 0 < 2 * a := by nlinarith
  -- Multiply both sides by `2*a` (positive) and reduce to a square.
  refine (le_div_iff₀ hden).2 ?_
  have hsq : 0 ≤ (a * t - b) ^ 2 := sq_nonneg (a * t - b)
  -- `b^2 - ((-a/2)*t^2 + b*t)*(2a) = (a*t - b)^2`.
  have hident :
      b ^ 2 - (- (a / 2) * t ^ 2 + b * t) * (2 * a) = (a * t - b) ^ 2 := by
    ring
  have : (- (a / 2) * t ^ 2 + b * t) * (2 * a) ≤ b ^ 2 := by
    have : 0 ≤ b ^ 2 - (- (a / 2) * t ^ 2 + b * t) * (2 * a) := by
      -- Rewrite the difference as a square.
      rw [hident]
      exact hsq
    linarith
  simpa [mul_comm, mul_left_comm, mul_assoc] using this

/-- Upper bound on `⟪ξ,η⟫` when `η ∈ quadraticOverLinearSupportSet` and `ξ 0 > 0`. -/
private lemma supportSet_dotProduct_le_quadraticBound {ξ η : Fin 2 → Real}
    (hξ : 0 < ξ 0) (hη : η ∈ quadraticOverLinearSupportSet) :
    (dotProduct ξ η : Real) ≤ (ξ 1) ^ 2 / (2 * ξ 0) := by
  have hη0 : η 0 ≤ - (η 1 ^ 2) / 2 := by
    have : η 0 + η 1 ^ 2 / 2 ≤ 0 := hη
    linarith
  have hmul :
      ξ 0 * η 0 ≤ ξ 0 * (- (η 1 ^ 2) / 2) :=
    mul_le_mul_of_nonneg_left hη0 (le_of_lt hξ)
  have hdot_le :
      dotProduct ξ η ≤ ξ 0 * (- (η 1 ^ 2) / 2) + ξ 1 * η 1 := by
    -- Expand `dotProduct` on `Fin 2` and use the bound on `η 0`.
    have : ξ 0 * η 0 + ξ 1 * η 1 ≤ ξ 0 * (- (η 1 ^ 2) / 2) + ξ 1 * η 1 := by
      linarith [hmul]
    simpa [dotProduct, Fin.sum_univ_two, add_assoc, add_left_comm, add_comm] using this
  have hquad :
      ξ 0 * (- (η 1 ^ 2) / 2) + ξ 1 * η 1 ≤ (ξ 1) ^ 2 / (2 * ξ 0) := by
    -- Rewrite as `(- (ξ0/2) * t^2 + ξ1*t) ≤ ξ1^2/(2*ξ0)` with `t = η1`.
    have := concave_quadratic_bound (a := ξ 0) (b := ξ 1) (t := η 1) hξ
    have hrew :
        ξ 0 * (- (η 1 ^ 2) / 2) + ξ 1 * η 1 = - (ξ 0 / 2) * (η 1) ^ 2 + ξ 1 * η 1 := by
      ring
    simpa [hrew]
  exact le_trans hdot_le hquad

/-- For `ξ 0 > 0`, there is `η ∈ quadraticOverLinearSupportSet` attaining the quadratic bound. -/
private lemma exists_supportSet_attains_quadraticBound {ξ : Fin 2 → Real} (hξ : 0 < ξ 0) :
    ∃ η ∈ quadraticOverLinearSupportSet,
      (dotProduct ξ η : Real) = (ξ 1) ^ 2 / (2 * ξ 0) := by
  classical
  let t : Real := ξ 1 / ξ 0
  let η : Fin 2 → Real := ![-(t ^ 2) / 2, t]
  refine ⟨η, ?_, ?_⟩
  · -- Membership in the support set is by equality.
    have : η 0 + η 1 ^ 2 / 2 = 0 := by
      simp [η, t]
      ring
    have : η 0 + η 1 ^ 2 / 2 ≤ 0 := by simp [this]
    simpa [quadraticOverLinearSupportSet] using this
  · have hξ0 : ξ 0 ≠ 0 := ne_of_gt hξ
    -- Compute `⟪ξ,η⟫` explicitly.
    have hη0 : η 0 = -(t ^ 2) / 2 := by simp [η]
    have hη1 : η 1 = t := by simp [η]
    have hdot : (dotProduct ξ η : Real) = ξ 0 * (-(t ^ 2) / 2) + ξ 1 * t := by
      calc
        (dotProduct ξ η : Real) = ξ 0 * η 0 + ξ 1 * η 1 := by simp [dotProduct, Fin.sum_univ_two]
        _ = ξ 0 * (-(t ^ 2) / 2) + ξ 1 * t := by simp [hη0, hη1]
    -- Simplify to the claimed value.
    -- We use `field_simp` to clear denominators in `t = ξ1/ξ0`.
    have hsimp : ξ 0 * (-(t ^ 2) / 2) + ξ 1 * t = (ξ 1) ^ 2 / (2 * ξ 0) := by
      -- `t = ξ1/ξ0`.
      simp [t, div_eq_mul_inv]
      field_simp [hξ0]
      ring
    exact hdot.trans hsimp

/-- `ξ = 0` in `Fin 2 → ℝ` iff both coordinates are zero. -/
private lemma fin2_eq_zero_iff (ξ : Fin 2 → Real) : ξ = 0 ↔ ξ 0 = 0 ∧ ξ 1 = 0 := by
  constructor
  · intro h
    subst h
    simp
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i <;> simp [h0, h1]

/-- If `ξ 0 > 0`, the support supremum equals the quadratic bound. -/
private lemma sSup_quadraticOverLinearSupportValues_of_pos {ξ : Fin 2 → Real} (hξ : 0 < ξ 0) :
    sSup (quadraticOverLinearSupportValues ξ) = (( (ξ 1) ^ 2 / (2 * ξ 0) : Real) : EReal) := by
  classical
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    intro z hz
    rcases hz with ⟨η, hη, rfl⟩
    exact (EReal.coe_le_coe_iff.2 (supportSet_dotProduct_le_quadraticBound
      (ξ := ξ) (η := η) hξ hη))
  · rcases exists_supportSet_attains_quadraticBound (ξ := ξ) hξ with ⟨η, hη, hdot⟩
    have hzmem :
        ((dotProduct ξ η : Real) : EReal) ∈ quadraticOverLinearSupportValues ξ :=
      ⟨η, hη, rfl⟩
    simpa [hdot] using (le_sSup hzmem)

/-- For `ξ = 0`, the support supremum equals `0`. -/
private lemma sSup_quadraticOverLinearSupportValues_zero :
    sSup (quadraticOverLinearSupportValues (0 : Fin 2 → Real)) = (0 : EReal) := by
  classical
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    intro z hz
    rcases hz with ⟨η, hη, rfl⟩
    simp
  · have hη : (0 : Fin 2 → Real) ∈ quadraticOverLinearSupportSet := by
      simp [quadraticOverLinearSupportSet]
    have hzmem :
        ((dotProduct (0 : Fin 2 → Real) (0 : Fin 2 → Real) : Real) : EReal) ∈
          quadraticOverLinearSupportValues (0 : Fin 2 → Real) :=
      ⟨0, hη, rfl⟩
    simpa [dotProduct, Fin.sum_univ_two] using (le_sSup hzmem)

/-- If `ξ 0 < 0`, the support supremum is `⊤` (unbounded above). -/
private lemma sSup_quadraticOverLinearSupportValues_eq_top_of_neg {ξ : Fin 2 → Real} (hξ : ξ 0 < 0) :
    sSup (quadraticOverLinearSupportValues ξ) = (⊤ : EReal) := by
  classical
  refine (sSup_eq_top).2 ?_
  intro b hb
  rcases EReal.exists_between_coe_real hb with ⟨r, hbr, _⟩
  let M : Real := max 0 r + 1
  have hrM : r < M := by
    have hrle : r ≤ max 0 r := le_max_right 0 r
    have : max 0 r < max 0 r + 1 := lt_add_one (max 0 r)
    exact lt_of_le_of_lt hrle this
  have hMpos : 0 < M := by
    have : 0 ≤ max 0 r := le_max_left 0 r
    linarith [this]
  have hbM : b < (M : EReal) :=
    lt_trans hbr ((EReal.coe_lt_coe_iff).2 hrM)
  -- Choose `η = (M/ξ0, 0)`, which lies in the support set since `M/ξ0 ≤ 0` for `ξ0 < 0`.
  let η : Fin 2 → Real := ![M / (ξ 0), 0]
  have hηmem : η ∈ quadraticOverLinearSupportSet := by
    have hη0 : η 0 ≤ 0 := by
      have : M / (ξ 0) < 0 := div_neg_of_pos_of_neg hMpos hξ
      exact le_of_lt this
    simpa [quadraticOverLinearSupportSet, η] using hη0
  have hξ0 : ξ 0 ≠ 0 := ne_of_lt hξ
  have hdot : (dotProduct ξ η : Real) = M := by
    have hη0 : η 0 = M / (ξ 0) := by simp [η]
    have hη1 : η 1 = 0 := by simp [η]
    calc
      (dotProduct ξ η : Real) = ξ 0 * η 0 + ξ 1 * η 1 := by simp [dotProduct, Fin.sum_univ_two]
      _ = ξ 0 * (M / (ξ 0)) + ξ 1 * 0 := by simp [hη0, hη1]
      _ = ξ 0 * (M / (ξ 0)) := by ring
      _ = ξ 0 * M / (ξ 0) := by
        simp [div_eq_mul_inv, mul_assoc]
      _ = M := by
        simpa using (mul_div_cancel_left₀ (b := M) (a := ξ 0) hξ0)
  refine ⟨(M : EReal), ⟨η, hηmem, by simp [hdot]⟩, hbM⟩

/-- If `ξ 0 = 0` and `ξ 1 ≠ 0`, the support supremum is `⊤` (unbounded above). -/
private lemma sSup_quadraticOverLinearSupportValues_eq_top_of_zero_ne {ξ : Fin 2 → Real}
    (hξ0 : ξ 0 = 0) (hξ1 : ξ 1 ≠ 0) :
    sSup (quadraticOverLinearSupportValues ξ) = (⊤ : EReal) := by
  classical
  refine (sSup_eq_top).2 ?_
  intro b hb
  rcases EReal.exists_between_coe_real hb with ⟨r, hbr, _⟩
  let M : Real := max 0 r + 1
  have hrM : r < M := by
    have hrle : r ≤ max 0 r := le_max_right 0 r
    have : max 0 r < max 0 r + 1 := lt_add_one (max 0 r)
    exact lt_of_le_of_lt hrle this
  have hMpos : 0 < M := by
    have : 0 ≤ max 0 r := le_max_left 0 r
    linarith [this]
  have hbM : b < (M : EReal) :=
    lt_trans hbr ((EReal.coe_lt_coe_iff).2 hrM)
  let t : Real := M / (ξ 1)
  let η : Fin 2 → Real := ![-(t ^ 2) / 2, t]
  have hηmem : η ∈ quadraticOverLinearSupportSet := by
    have : η 0 + η 1 ^ 2 / 2 = 0 := by
      simp [η]
      ring
    have : η 0 + η 1 ^ 2 / 2 ≤ 0 := by simp [this]
    simpa [quadraticOverLinearSupportSet] using this
  have hdot : (dotProduct ξ η : Real) = M := by
    calc
      (dotProduct ξ η : Real) = ξ 0 * η 0 + ξ 1 * η 1 := by simp [dotProduct, Fin.sum_univ_two]
      _ = ξ 1 * t := by simp [η, hξ0]
      _ = ξ 1 * (M / (ξ 1)) := by simp [t]
      _ = ξ 1 * M / (ξ 1) := by
        simp [div_eq_mul_inv, mul_assoc]
      _ = M := by
        simpa using (mul_div_cancel_left₀ (b := M) (a := ξ 1) hξ1)
  refine ⟨(M : EReal), ⟨η, hηmem, by simp [hdot]⟩, hbM⟩

/-- The supremum of the support values is the quadratic quotient for a positive first coordinate,
zero at the origin, and `⊤` elsewhere. -/
lemma sSup_quadraticOverLinearSupportValues (ξ : Fin 2 → Real) :
    sSup (quadraticOverLinearSupportValues ξ) =
      if ξ 0 > 0 then (( (ξ 1) ^ 2 / (2 * ξ 0) : Real) : EReal)
      else if ξ 0 = 0 ∧ ξ 1 = 0 then (0 : EReal)
      else (⊤ : EReal) := by
  by_cases hpos : ξ 0 > 0
  · simpa [hpos] using sSup_quadraticOverLinearSupportValues_of_pos (ξ := ξ) hpos
  · by_cases hzero : ξ 0 = 0 ∧ ξ 1 = 0
    · have hξ : ξ = 0 := (fin2_eq_zero_iff ξ).2 hzero
      subst hξ
      simp [sSup_quadraticOverLinearSupportValues_zero]
    · have hle0 : ξ 0 ≤ 0 := le_of_not_gt hpos
      by_cases hneg : ξ 0 < 0
      · simpa [hpos, hzero] using sSup_quadraticOverLinearSupportValues_eq_top_of_neg (ξ := ξ) hneg
      · have hξ0 : ξ 0 = 0 := le_antisymm hle0 (le_of_not_gt hneg)
        have hξ1 : ξ 1 ≠ 0 := by
          intro h
          exact hzero ⟨hξ0, h⟩
        simpa [hpos, hzero] using
          sSup_quadraticOverLinearSupportValues_eq_top_of_zero_ne (ξ := ξ) hξ0 hξ1

/-- The effective domain of the coordinate quadratic-over-linear function consists of the open
positive first-coordinate half-space and the origin. -/
theorem effectiveDomain_quadraticOverLinearFin2 :
    effectiveDomain (Set.univ : Set (Fin 2 → Real)) quadraticOverLinearEReal =
      {ξ : Fin 2 → Real | ξ 0 > 0} ∪ {0} := by
  ext ξ
  by_cases hpos : ξ 0 > 0
  · simp [effectiveDomain_eq, quadraticOverLinearEReal, hpos]
  · by_cases hzero : ξ 0 = 0 ∧ ξ 1 = 0
    · have hξ : ξ = 0 := (fin2_eq_zero_iff ξ).2 hzero
      simp [effectiveDomain_eq, quadraticOverLinearEReal, hξ]
    · have hξ : ξ ≠ 0 := by
        intro h
        subst h
        exact hzero ⟨rfl, rfl⟩
      simp [effectiveDomain_eq, quadraticOverLinearEReal, hpos, hzero, hξ]

/-- The hypograph `η₀ + η₁² / 2 ≤ 0` of the negative half-square is convex. -/
theorem convex_quadraticOverLinearSupportSet :
    Convex ℝ quadraticOverLinearSupportSet := by
  intro η hη θ hθ a b ha hb hab
  have hη0 : η 0 ≤ - (η 1 ^ 2) / 2 := by
    have hη' : η 0 + η 1 ^ 2 / 2 ≤ 0 := hη
    have hη0' : η 0 ≤ - (η 1 ^ 2 / 2) := by
      have := add_le_add_right hη' (-(η 1 ^ 2 / 2))
      simpa [add_assoc, add_left_comm, add_comm] using this
    simpa [neg_div] using hη0'
  have hθ0 : θ 0 ≤ - (θ 1 ^ 2) / 2 := by
    have hθ' : θ 0 + θ 1 ^ 2 / 2 ≤ 0 := hθ
    have hθ0' : θ 0 ≤ - (θ 1 ^ 2 / 2) := by
      have := add_le_add_right hθ' (-(θ 1 ^ 2 / 2))
      simpa [add_assoc, add_left_comm, add_comm] using this
    simpa [neg_div] using hθ0'
  have hsquare :
      (a * η 1 + b * θ 1) ^ 2 ≤ a * (η 1) ^ 2 + b * (θ 1) ^ 2 := by
    have hb' : b = 1 - a := by linarith [hab]
    have hnonneg : 0 ≤ a * b * (η 1 - θ 1) ^ 2 := by
      exact mul_nonneg (mul_nonneg ha hb) (sq_nonneg (η 1 - θ 1))
    have hdiff :
        a * (η 1) ^ 2 + b * (θ 1) ^ 2 - (a * η 1 + b * θ 1) ^ 2 =
          a * b * (η 1 - θ 1) ^ 2 := by
      -- Reduce to the usual variance identity using `b = 1 - a`.
      simp [hb', pow_two]
      ring
    have : 0 ≤ a * (η 1) ^ 2 + b * (θ 1) ^ 2 - (a * η 1 + b * θ 1) ^ 2 := by
      simpa [hdiff] using hnonneg
    linarith
  have h0le :
      a * η 0 + b * θ 0 ≤ a * (- (η 1 ^ 2) / 2) + b * (- (θ 1 ^ 2) / 2) := by
    exact add_le_add (mul_le_mul_of_nonneg_left hη0 ha) (mul_le_mul_of_nonneg_left hθ0 hb)
  have hsqdiv :
      (a * η 1 + b * θ 1) ^ 2 / 2 ≤ (a * (η 1) ^ 2 + b * (θ 1) ^ 2) / 2 := by
    exact div_le_div_of_nonneg_right hsquare (by linarith : 0 ≤ (2 : Real))
  have hsum :
      (a * η 0 + b * θ 0) + (a * η 1 + b * θ 1) ^ 2 / 2 ≤
        a * (- (η 1 ^ 2) / 2) + b * (- (θ 1 ^ 2) / 2) + (a * (η 1) ^ 2 + b * (θ 1) ^ 2) / 2 :=
    add_le_add h0le hsqdiv
  have hcancel :
      a * (- (η 1 ^ 2) / 2) + b * (- (θ 1 ^ 2) / 2) + (a * (η 1) ^ 2 + b * (θ 1) ^ 2) / 2 = 0 := by
    ring
  have : (a * η 0 + b * θ 0) + (a * η 1 + b * θ 1) ^ 2 / 2 ≤ 0 := by
    exact le_trans hsum (by simp [hcancel])
  simpa [quadraticOverLinearSupportSet, smul_eq_mul, Pi.add_apply, Pi.smul_apply, add_assoc,
    add_left_comm, add_comm, mul_add, add_mul] using this

/-- The coordinate quadratic-over-linear function is the extended-real support function of
the hypograph of the negative half-square. -/
theorem quadraticOverLinearFin2_eq_supportFunction :
    quadraticOverLinearEReal =
      fun ξ =>
        sSup
          {z : EReal |
            ∃ η ∈ quadraticOverLinearSupportSet, z = ((dotProduct ξ η : Real) : EReal)} := by
  funext ξ
  change quadraticOverLinearEReal ξ = sSup (quadraticOverLinearSupportValues ξ)
  rw [sSup_quadraticOverLinearSupportValues]
  rfl

/-- The extended-real quadratic-over-linear function on two coordinates is convex on
the whole coordinate space. -/
theorem convexFunctionOn_quadraticOverLinearEReal :
    ConvexFunctionOn (Set.univ : Set (Fin 2 → Real)) quadraticOverLinearEReal := by
  rw [quadraticOverLinearFin2_eq_supportFunction]
  exact convexFunctionOn_supportFunctionEReal quadraticOverLinearSupportSet

namespace ReasLib

/-- The real quadratic perspective is convex on the open half-space where its denominator
coordinate is positive, with no sign restriction on the numerator coordinate. -/
theorem convexOn_quadraticOverLinear_pos :
    ConvexOn ℝ {x : Fin 2 → ℝ | 0 < x 0} (fun x => x 1 ^ 2 / (2 * x 0)) := by
  have hhalf : Convex ℝ {x : Fin 2 → ℝ | 0 < x 0} :=
    convex_halfSpace_gt (LinearMap.proj (0 : Fin 2)).isLinear 0
  rw [convexOn_iff_forall_pos]
  refine ⟨hhalf, ?_⟩
  intro x hx y hy a b ha hb hab
  have hx0 : 0 < x 0 := hx
  have hy0 : 0 < y 0 := hy
  have hz0 : 0 < a * x 0 + b * y 0 := add_pos (mul_pos ha hx0) (mul_pos hb hy0)
  have hnotbot : ∀ x ∈ (Set.univ : Set (Fin 2 → ℝ)), quadraticOverLinearEReal x ≠ ⊥ :=
    fun x _ => by
      rw [quadraticOverLinearEReal_eq_quadratic_over_linear]
      exact quadratic_over_linear_ne_bot _ _
  have hsegment :=
    (convexFunctionOn_iff_segment_inequality (C := Set.univ)
      convex_univ hnotbot).1 convexFunctionOn_quadraticOverLinearEReal
  have h := hsegment x (Set.mem_univ x) y (Set.mem_univ y) b hb (by linarith)
  have hab' : 1 - b = a := by linarith
  rw [hab'] at h
  simpa [quadraticOverLinearEReal, hx0, hy0, hz0, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    ← EReal.coe_mul, ← EReal.coe_add] using h

end ReasLib

/-- The quadratic-over-linear function is continuous in the ambient space at every nonzero
point of its effective domain. -/
theorem continuousAt_quadraticOverLinearFin2_of_mem_effectiveDomain {x : Fin 2 → Real}
    (hx : x ∈ effectiveDomain (Set.univ : Set (Fin 2 → Real)) quadraticOverLinearEReal)
    (hx0 : x ≠ 0) :
    ContinuousAt quadraticOverLinearEReal x := by
  -- From the effective-domain characterization, nonzero points in the domain satisfy `x 0 > 0`.
  have hx' :
      x ∈ ({ξ : Fin 2 → Real | ξ 0 > 0} ∪ {0}) := by
    simpa [effectiveDomain_quadraticOverLinearFin2] using hx
  have hxpos : x 0 > 0 := by
    rcases hx' with hxpos | hxzero
    · exact hxpos
    · exact (hx0 (by simpa using hxzero)).elim
  have hopen : IsOpen {y : Fin 2 → Real | y 0 > 0} :=
    isOpen_Ioi.preimage (continuous_apply 0)
  have hxmem : x ∈ {y : Fin 2 → Real | y 0 > 0} := hxpos
  have h_eventually : ∀ᶠ y in nhds x, y 0 > 0 :=
    Filter.eventually_iff.mpr (hopen.mem_nhds hxmem)
  have hEq :
      (fun y => quadraticOverLinearEReal y) =ᶠ[nhds x]
        fun y => (((y 1) ^ 2 / (2 * y 0) : Real) : EReal) := by
    filter_upwards [h_eventually] with y hy
    simp [quadraticOverLinearEReal, hy]
  have hxden : (2 * x 0) ≠ 0 := by nlinarith [hxpos.ne']
  have hcontReal :
      ContinuousAt (fun y : Fin 2 → Real => (y 1) ^ 2 / (2 * y 0)) x := by
    have hnum : ContinuousAt (fun y : Fin 2 → Real => (y 1) ^ 2) x :=
      (continuous_apply 1).continuousAt.fun_pow 2
    have hden : ContinuousAt (fun y : Fin 2 → Real => (2 * y 0)) x :=
      (continuousAt_const : ContinuousAt (fun _ : Fin 2 → ℝ => (2 : ℝ)) x).fun_mul
        (continuous_apply 0).continuousAt
    exact hnum.div hden hxden
  have hcontE :
      ContinuousAt (fun y : Fin 2 → Real => (((y 1) ^ 2 / (2 * y 0) : Real) : EReal)) x :=
    ContinuousAt.comp (x := x)
      (f := fun y : Fin 2 → Real => (y 1) ^ 2 / (2 * y 0))
      (g := fun r : Real => (r : EReal))
      (hg := continuous_coe_real_ereal.continuousAt) (hf := hcontReal)
  exact hcontE.congr_of_eventuallyEq hEq

open scoped Topology

/-- The extended-real coordinate quadratic-over-linear function is lower semicontinuous
at the origin. -/
theorem lowerSemicontinuousAt_quadraticOverLinearEReal_zero :
    LowerSemicontinuousAt quadraticOverLinearEReal (0 : Fin 2 → Real) := by
  intro y hy
  have hy0 : y < (0 : EReal) := by
    simpa [quadraticOverLinearEReal] using hy
  refine Filter.Eventually.of_forall ?_
  intro ξ
  exact lt_of_lt_of_le hy0 (zero_le_quadraticOverLinearFin2 ξ)

/-- For `α > 0`, the extended-real coordinate quadratic-over-linear function tends to
`α` along `(t² / (2α), t)` as `t` tends to zero through nonzero values. -/
theorem tendsto_quadraticOverLinearEReal_along_parabola {α : Real} (hα : 0 < α) :
    Filter.Tendsto
      (fun t : Real =>
        quadraticOverLinearEReal
          (![t ^ 2 / (2 * α), t] : Fin 2 → Real))
      (nhdsWithin (0 : Real) ({0}ᶜ)) (nhds (α : EReal)) := by
  have hne : ∀ᶠ t : Real in nhdsWithin (0 : Real) ({0}ᶜ), t ≠ 0 := by
    exact Filter.eventually_iff.mpr self_mem_nhdsWithin
  have hEq :
      (fun t : Real =>
          quadraticOverLinearEReal (![t ^ 2 / (2 * α), t] : Fin 2 → Real)) =ᶠ[
        nhdsWithin (0 : Real) ({0}ᶜ)] fun _ => (α : EReal) := by
    filter_upwards [hne] with t ht
    have ht2 : 0 < t ^ 2 := by
      simpa [pow_two] using sq_pos_of_ne_zero ht
    have hξpos : (t ^ 2 / (2 * α)) > 0 := by
      exact div_pos ht2 (by nlinarith)
    have hreal : t ^ 2 / (2 * (t ^ 2 / (2 * α))) = α := by
      have ht2ne : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
      have hαne : α ≠ 0 := ne_of_gt hα
      field_simp [ht2ne, hαne]
    simp [quadraticOverLinearEReal, hξpos, hreal]
  have htend :
      Filter.Tendsto (fun _ : Real => (α : EReal))
        (nhdsWithin (0 : Real) ({0}ᶜ)) (nhds (α : EReal)) :=
    tendsto_const_nhds
  exact htend.congr' hEq.symm

/-- The extended-real coordinate quadratic-over-linear function is discontinuous
at the origin. -/
theorem not_continuousAt_quadraticOverLinearEReal_zero :
    ¬ ContinuousAt quadraticOverLinearEReal (0 : Fin 2 → Real) := by
  intro hcont
  -- Use the parabola approach with `α = 1` to get a limit different from `f 0 = 0`.
  have hpar :
      Filter.Tendsto
        (fun t : Real =>
          quadraticOverLinearEReal (![t ^ 2 / (2 * (1 : Real)), t] : Fin 2 → Real))
        (nhdsWithin (0 : Real) ({0}ᶜ)) (nhds ((1 : Real) : EReal)) :=
    (tendsto_quadraticOverLinearEReal_along_parabola (α := (1 : Real)) (by norm_num))
  -- Continuity at `0` would force the same path to tend to `f 0 = 0`.
  let g : Real → Fin 2 → Real := fun t => (![t ^ 2 / (2 * (1 : Real)), t] : Fin 2 → Real)
  have hg : Filter.Tendsto g (nhdsWithin (0 : Real) ({0}ᶜ)) (nhds (0 : Fin 2 → Real)) := by
    have hg' : ContinuousAt g (0 : Real) := by
      -- Prove continuity componentwise.
      refine (continuousAt_pi.2 ?_)
      intro i
      fin_cases i
      · -- First coordinate: `t ↦ t^2 / 2`.
        have hpow : ContinuousAt (fun t : Real => t ^ 2) (0 : Real) :=
          (continuousAt_id.pow 2)
        have hmul :
            ContinuousAt (fun t : Real => t ^ 2 * (2 * (1 : Real))⁻¹) (0 : Real) :=
          hpow.mul continuousAt_const
        simpa [g, div_eq_mul_inv, mul_assoc] using hmul
      · -- Second coordinate: `t ↦ t`.
        change ContinuousAt (fun t : Real => t) (0 : Real)
        exact continuousAt_id
    have : Filter.Tendsto g (nhds (0 : Real)) (nhds (g 0)) := hg'.tendsto
    have hg0 : g 0 = (0 : Fin 2 → Real) := by
      ext i
      fin_cases i <;> simp [g]
    have := this.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set Real)))
    simpa [hg0] using this
  have hcomp :
      Filter.Tendsto (fun t => quadraticOverLinearEReal (g t))
        (nhdsWithin (0 : Real) ({0}ᶜ)) (nhds (quadraticOverLinearEReal (0 : Fin 2 → Real))) :=
    (hcont.tendsto.comp hg)
  have huniq := tendsto_nhds_unique hpar (by simpa [g] using hcomp)
  have hf0 : quadraticOverLinearEReal (0 : Fin 2 → Real) = (0 : EReal) := by
    simp [quadraticOverLinearEReal]
  have huniq' : ((1 : Real) : EReal) = (0 : EReal) := by
    have huniq' := huniq
    simp [hf0] at huniq'
  have : (1 : Real) = 0 := EReal.coe_injective huniq'
  exact one_ne_zero this

/-- For a direction `x` with `x 0 > 0`, the extended-real coordinate quadratic-over-linear
function at `t • x` tends to zero as `t` tends to zero through positive values. -/
theorem tendsto_quadraticOverLinearEReal_smul_of_pos {x : Fin 2 → Real} (hx : x 0 > 0) :
    Filter.Tendsto (fun t : Real => quadraticOverLinearEReal (t • x))
      (nhdsWithin (0 : Real) (Set.Ioi 0)) (nhds (0 : EReal)) := by
  have htpos : ∀ᶠ t : Real in nhdsWithin (0 : Real) (Set.Ioi 0), 0 < t := by
    exact Filter.eventually_iff.mpr self_mem_nhdsWithin
  have hEq :
      (fun t : Real => quadraticOverLinearEReal (t • x)) =ᶠ[
        nhdsWithin (0 : Real) (Set.Ioi 0)]
        fun t => ((t * ((x 1) ^ 2 / (2 * x 0)) : Real) : EReal) := by
    filter_upwards [htpos] with t ht
    have hξpos : t * x 0 > 0 := mul_pos ht hx
    have htne : t ≠ 0 := ne_of_gt ht
    have hx0ne : x 0 ≠ 0 := ne_of_gt hx
    have hreal :
        ((t * x 1) ^ 2) / (2 * (t * x 0)) = t * ((x 1) ^ 2 / (2 * x 0)) := by
      field_simp [htne, hx0ne]
    have hval :
        quadraticOverLinearEReal (t • x) =
          (((t * x 1) ^ 2 / (2 * (t * x 0)) : Real) : EReal) := by
      simp [quadraticOverLinearEReal, Pi.smul_apply, smul_eq_mul, hξpos]
    -- Rewrite the real expression to get the claimed form.
    simp [hval, hreal]
  have ht0 :
      Filter.Tendsto (fun t : Real => t * ((x 1) ^ 2 / (2 * x 0)))
        (nhdsWithin (0 : Real) (Set.Ioi 0)) (nhds (0 : Real)) := by
    have ht' :
        Filter.Tendsto (fun t : Real => t) (nhdsWithin (0 : Real) (Set.Ioi 0)) (nhds (0 : Real)) :=
      (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds)
    simpa [mul_assoc] using ht'.mul_const ((x 1) ^ 2 / (2 * x 0))
  have hcoe :
      Filter.Tendsto (fun r : Real => (r : EReal)) (nhds (0 : Real)) (nhds (0 : EReal)) :=
    (continuous_coe_real_ereal.tendsto 0)
  have hlim :
      Filter.Tendsto (fun t : Real => ((t * ((x 1) ^ 2 / (2 * x 0)) : Real) : EReal))
        (nhdsWithin (0 : Real) (Set.Ioi 0)) (nhds (0 : EReal)) :=
    hcoe.comp ht0
  exact hlim.congr' hEq.symm
