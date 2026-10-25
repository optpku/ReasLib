module

public import ReasLib.Analysis.Convex.Conjugate.Norm

@[expose] public section

universe u

open Metric

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

#check (normConjugate_eq_zero_of_norm_le_one :
    ∀ {y : StrongDual ℝ E}, ‖y‖ ≤ 1 →
      conjugate_function (fun x : E ↦ (‖x‖ : EReal)) y = 0)

#check (exists_eval_sub_norm_pos_of_one_lt_norm :
    ∀ {y : StrongDual ℝ E}, 1 < ‖y‖ → ∃ x : E, 0 < y x - ‖x‖)

#check (normConjugate_eq_top_of_one_lt_norm :
    ∀ {y : StrongDual ℝ E}, 1 < ‖y‖ →
      conjugate_function (fun x : E ↦ (‖x‖ : EReal)) y = ⊤)

/- Proposition 4.18: the Fenchel conjugate of the norm is the extended indicator of the
closed unit ball in the continuous dual. -/
#check (norm_conjugate_eq_extendedIndicator_closedBall :
    (fun y : StrongDual ℝ E ↦ conjugate_function (fun x : E ↦ (‖x‖ : EReal)) y) =
      δ_ (closedBall (0 : StrongDual ℝ E) 1))

#check (norm_conjugate_apply_eq_extendedIndicator_closedBall :
    ∀ (y : StrongDual ℝ E),
      conjugate_function (fun x : E ↦ (‖x‖ : EReal)) y =
        (δ_ (closedBall (0 : StrongDual ℝ E) 1)) y)

#check (norm_conjugate_eq_if_norm_le_one :
    ∀ (y : StrongDual ℝ E),
      conjugate_function (fun x : E ↦ (‖x‖ : EReal)) y =
        if ‖y‖ ≤ 1 then (0 : EReal) else ⊤)
