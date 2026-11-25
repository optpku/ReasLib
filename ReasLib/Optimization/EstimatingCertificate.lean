module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs

@[expose] public section

noncomputable section

open scoped BigOperators

namespace ReasLib.Optimization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The shifted sum of the first `t` weights `a (k + 1)` for `k < t`. -/
def shiftedWeightSum (a : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ k ∈ Finset.range t, a (k + 1)

/-- On the feasible set `Q`, sum the affine models at the first `t` iterates, with `ψ` added
to each model before weighting by `a (k + 1)`. -/
def linearEstimatingFunction
    (Q : Set E) (a : ℕ → ℝ) (f : E → ℝ) (gradF : E → E) (ψ : Q → ℝ) (xSeq : ℕ → Q)
    (t : ℕ) : Q → ℝ :=
  fun x ↦
    ∑ k ∈ Finset.range t,
      a (k + 1) *
        (f (xSeq k) + inner ℝ (gradF (xSeq k)) ((x : E) - (xSeq k : E)) + ψ x)

/-- The linear estimating accuracy certificate is the real infimum of the estimating function
on `Q`, divided by the shifted weight sum. -/
def linearEstimatingAccuracyCertificate
    (Q : Set E) (a : ℕ → ℝ) (f : E → ℝ) (gradF : E → E) (ψ : Q → ℝ) (xSeq : ℕ → Q)
    (t : ℕ) : ℝ :=
  sInf (Set.range (linearEstimatingFunction Q a f gradF ψ xSeq t)) / shiftedWeightSum a t

end ReasLib.Optimization
