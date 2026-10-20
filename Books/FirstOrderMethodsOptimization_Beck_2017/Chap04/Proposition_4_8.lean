module

public import FirstOrderMethodsOptimization_Beck_2017.Chap04.Definition_4_1
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic
public import ReasLib.Analysis.Convex.NegativeLog

@[expose] public section

#check (negative_log_barrier : ℝ → EReal)

#check (negative_log_barrier_of_pos : ∀ {x : ℝ} (hx : 0 < x),
    negative_log_barrier x = ((-Real.log x : ℝ) : EReal))

#check (negative_log_barrier_of_nonpos : ∀ {x : ℝ} (hx : x ≤ 0),
    negative_log_barrier x = ⊤)

#check (negativeLogBarrierPairingRange_eq_insertBotImage : ∀ (y : ℝ),
    Set.range
        (fun x : ℝ ↦ (((InnerProductSpace.toDualMap ℝ ℝ y) x : ℝ) : EReal) -
          negative_log_barrier x) =
      insert ⊥ ((fun x : ℝ ↦ ((x * y + Real.log x : ℝ) : EReal)) '' Set.Ioi (0 : ℝ)))

#check (negative_log_barrier_conjugate_eq_sSup_Ioi : ∀ (y : ℝ),
    (negative_log_barrier∗) y =
      sSup ((fun x : ℝ ↦ ((x * y + Real.log x : ℝ) : EReal)) '' Set.Ioi (0 : ℝ)))

#check (negativeLogBarrierObjectiveAtCriticalPoint : ∀ (y : ℝ) (hy : y < 0),
    let x0 := -1 / y
    x0 ∈ Set.Ioi (0 : ℝ) ∧ x0 * y + Real.log x0 = -1 - Real.log (-y))

#check (negativeLogBarrierObjective_le_conjugateValue_of_neg : ∀ (y x : ℝ) (hy : y < 0) (hx : x ∈ Set.Ioi (0 : ℝ)),
    x * y + Real.log x ≤ -1 - Real.log (-y))

#check (negativeLogBarrierObjectiveEReal_isGreatest_of_neg : ∀ (y : ℝ) (hy : y < 0),
    IsGreatest
      ((fun x : ℝ ↦ ((x * y + Real.log x : ℝ) : EReal)) '' Set.Ioi (0 : ℝ))
      (((-1 - Real.log (-y) : ℝ) : EReal)))

#check (negativeLogBarrierObjectiveAboveAnyReal_of_nonneg : ∀ (y : ℝ) (hy0 : 0 ≤ y),
    ∀ z : ℝ, ∃ x ∈ Set.Ioi (0 : ℝ), z < x * y + Real.log x)

/- Proposition 4.8: the scalar Fenchel conjugate of the negative-log barrier equals
`-1 - log (-y)` for `y < 0` and `∞` for `y ≥ 0`. -/
#check (negative_log_barrier_conjugate_eq : ∀ (y : ℝ),
    (negative_log_barrier∗) y =
      if y < 0 then ((-1 - Real.log (-y) : ℝ) : EReal) else ⊤)
