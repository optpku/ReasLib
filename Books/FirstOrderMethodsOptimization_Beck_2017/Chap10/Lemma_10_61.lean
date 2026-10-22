module

public import ReasLib.Analysis.Normed.StrongDual
public import FirstOrderMethodsOptimization_Beck_2017.Chap01.Lemma_1_1

@[expose] public section

universe u

open Metric

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Lemma 10.61 [primal counterparts]: the closed-unit-ball vectors where a continuous
real-linear functional attains its operator norm. -/
#check (primalCounterparts : (E →L[ℝ] ℝ) → Set E)

/- Lemma 10.61 [absolute evaluation bound]: a maximizer on the closed unit ball controls
the norm of every evaluation on that ball. -/
#check (norm_apply_le_of_isMaxOn_closedBall :
    ∀ {a : E →L[ℝ] ℝ} {x0 x : E}
      (_hx0 : x0 ∈ closedBall (0 : E) 1)
      (hmax : IsMaxOn a (closedBall (0 : E) 1) x0)
      (hx : x ∈ closedBall (0 : E) 1), ‖a x‖ ≤ a x0)

/- Lemma 10.61 [operator norm bound]: a maximizer on the closed unit ball attains at least
the operator norm of the functional. -/
#check (norm_le_apply_of_isMaxOn_closedBall :
    ∀ {a : E →L[ℝ] ℝ} {x0 : E}
      (hx0 : x0 ∈ closedBall (0 : E) 1)
      (hmax : IsMaxOn a (closedBall (0 : E) 1) x0), ‖a‖ ≤ a x0)

/- Lemma 10.61 [maximality characterization]: primal counterparts are exactly the vectors
in the closed unit ball that maximize the functional on that ball. -/
#check (mem_Λ_iff :
    ∀ {a : E →L[ℝ] ℝ} {aDagger : E},
      aDagger ∈ primalCounterparts a ↔
        aDagger ∈ closedBall (0 : E) 1 ∧ IsMaxOn a (closedBall (0 : E) 1) aDagger)

/- Lemma 10.61 (1): every primal counterpart of a nonzero functional has norm one. -/
#check (norm_eq_one_of_mem_primalCounterparts :
    ∀ {a : E →L[ℝ] ℝ} (ha : a ≠ 0) {aDagger : E}
      (haDagger : aDagger ∈ primalCounterparts a), ‖aDagger‖ = 1)

/- Lemma 10.61 (2): the primal counterparts of the zero functional form the closed unit ball. -/
#check (primalCounterparts_eq_closedBall_of_eq_zero :
    ∀ {a : E →L[ℝ] ℝ} (ha : a = 0),
      primalCounterparts a = closedBall (0 : E) 1)

/- Lemma 10.61 (3): the evaluation at every primal counterpart equals the operator norm. -/
#check (apply_eq_norm_of_mem_primalCounterparts :
    ∀ {a : E →L[ℝ] ℝ} {aDagger : E}
      (haDagger : aDagger ∈ primalCounterparts a), a aDagger = ‖a‖)
