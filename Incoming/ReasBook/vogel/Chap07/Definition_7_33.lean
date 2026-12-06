/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Order.Filter.AtTopBot.Basic
public import ReasLib.Analysis.InverseProblems.ParameterChoice

/- vogel | Chap07.Definition_7_33 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Definition_7_33

Definition 7.33 (1). A regularization parameter selection method with
parameter sequence `α` is exactly optimal relative to a benchmark sequence
`αopt` when `α n = αopt n` for all sufficiently large `n`. Choosing
`αopt = αₑ` gives the source notion of e-optimality, while `αopt = αₚ` gives
the analogous p-optimality notion. -/
#check (_root_.ParameterChoice.IsExactOptimal : (ℕ → ℝ) → (ℕ → ℝ) → Prop)

/- The eventual-threshold characterization of exact optimality. -/
#check (_root_.ParameterChoice.IsExactOptimal_iff : ∀ (α αopt : ℕ → ℝ),
  ParameterChoice.IsExactOptimal α αopt ↔ ∃ n₀, ∀ n ≥ n₀, α n = αopt n)

/- Definition 7.33 (2). A regularization parameter selection method with
parameter sequence `α` is asymptotically optimal relative to a benchmark
sequence `αopt` when `α` and `αopt` are asymptotically equivalent as
`n → ∞`. Choosing `αopt = αₑ` gives asymptotic e-optimality, and
`αopt = αₚ` gives the analogous p-optimality notion. -/
#check (_root_.ParameterChoice.IsAsymptoticallyOptimal : (ℕ → ℝ) → (ℕ → ℝ) → Prop)

/- An asymptotically optimal parameter sequence is asymptotically equivalent
to its benchmark sequence. -/
#check (_root_.ParameterChoice.IsAsymptoticallyOptimal.isEquivalent :
  ∀ {α αopt : ℕ → ℝ}, ParameterChoice.IsAsymptoticallyOptimal α αopt →
    Asymptotics.IsEquivalent Filter.atTop α αopt)

section

variable (α αopt : ℕ → ℝ) (c : ℝ)

/- If two parameter sequences are asymptotically optimal relative to each
other, then either sequence converges to a limit exactly when the other does. -/
#check (_root_.Asymptotics.IsEquivalent.tendsto_nhds_iff
  (l := Filter.atTop) (u := α) (v := αopt) (c := c) :
    ParameterChoice.IsAsymptoticallyOptimal α αopt →
      (Filter.Tendsto α Filter.atTop (nhds c) ↔ Filter.Tendsto αopt Filter.atTop (nhds c)))

end

/- A regularization parameter sequence `α` is order-optimal with order
constant `r` relative to a benchmark sequence `αopt` when `r` is positive and
`α` is asymptotically equivalent to `fun n ↦ r * αopt n`. -/
#check (_root_.ParameterChoice.IsOrderOptimalWith : ℝ → (ℕ → ℝ) → (ℕ → ℝ) → Prop)

/- An order-optimality witness carries a positive order constant. -/
#check (_root_.ParameterChoice.IsOrderOptimalWith.pos :
  ∀ {r : ℝ} {α αopt : ℕ → ℝ}, ParameterChoice.IsOrderOptimalWith r α αopt → 0 < r)

/- An order-optimality witness carries the corresponding asymptotic
equivalence. -/
#check (_root_.ParameterChoice.IsOrderOptimalWith.isEquivalent :
  ∀ {r : ℝ} {α αopt : ℕ → ℝ}, ParameterChoice.IsOrderOptimalWith r α αopt →
    Asymptotics.IsEquivalent Filter.atTop α (fun n ↦ r * αopt n))

/- The explicit positive-constant characterization of `IsOrderOptimalWith`. -/
#check (_root_.ParameterChoice.IsOrderOptimalWith_iff : ∀ (r : ℝ) (α αopt : ℕ → ℝ),
  ParameterChoice.IsOrderOptimalWith r α αopt ↔
    0 < r ∧ Asymptotics.IsEquivalent Filter.atTop α (fun n ↦ r * αopt n))

/- Definition 7.33 (3). A regularization parameter selection method with
parameter sequence `α` is order-optimal relative to a benchmark sequence
`αopt` when there exists a positive order constant `r` such that `α` is
asymptotically equivalent to `fun n ↦ r * αopt n` as `n → ∞`. Choosing
`αopt = αₑ` gives order e-optimality, and `αopt = αₚ` gives the analogous
p-optimality notion. -/
#check (_root_.ParameterChoice.IsOrderOptimal : (ℕ → ℝ) → (ℕ → ℝ) → Prop)

/- The explicit positive-constant characterization of `IsOrderOptimal`. -/
#check (_root_.ParameterChoice.IsOrderOptimal_iff : ∀ (α αopt : ℕ → ℝ),
  ParameterChoice.IsOrderOptimal α αopt ↔
    ∃ r : ℝ, 0 < r ∧ Asymptotics.IsEquivalent Filter.atTop α (fun n ↦ r * αopt n))

/- Definition 7.33 (4). A regularization parameter selection method is
mean-square convergent when its expected squared estimation-error sequence tends
to `0` as `n → ∞`. -/
#check (_root_.ParameterChoice.IsMeanSquareConvergent : (ℕ → ℝ) → Prop)

/- A mean-square convergent parameter choice has expected squared error
tending to `0`. -/
#check (_root_.ParameterChoice.IsMeanSquareConvergent.tendsto_zero :
  ∀ {expectedSqError : ℕ → ℝ}, ParameterChoice.IsMeanSquareConvergent expectedSqError →
    Filter.Tendsto expectedSqError Filter.atTop (nhds (0 : ℝ)))

/- Definition 7.33 (5). A regularization parameter selection method is
mean-square nonconvergent when its expected squared estimation-error sequence
does not tend to `0` as `n → ∞`. -/
#check (_root_.ParameterChoice.IsMeanSquareNonconvergent : (ℕ → ℝ) → Prop)

/- A mean-square nonconvergent parameter choice has expected squared error
that does not tend to `0`. -/
#check (_root_.ParameterChoice.IsMeanSquareNonconvergent.not_tendsto_zero :
  ∀ {expectedSqError : ℕ → ℝ}, ParameterChoice.IsMeanSquareNonconvergent expectedSqError →
    ¬ Filter.Tendsto expectedSqError Filter.atTop (nhds (0 : ℝ)))

/- A parameter choice is mean-square nonconvergent as soon as its expected
squared error fails to be mean-square convergent. -/
#check (_root_.ParameterChoice.isMeanSquareNonconvergent_of_not_meanSquareConvergent :
  ∀ {expectedSqError : ℕ → ℝ}, (¬ ParameterChoice.IsMeanSquareConvergent expectedSqError) →
    ParameterChoice.IsMeanSquareNonconvergent expectedSqError)
