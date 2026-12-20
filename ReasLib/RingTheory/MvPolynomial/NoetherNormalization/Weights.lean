/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Algebra.MvPolynomial.Basic
public import ReasLib.Data.Finsupp.Weight

@[expose] public section

/-!
# Dominating support weights

This leaf owns the purely combinatorial weight condition on the support of a
finite-variable multivariate polynomial. It is independent of a coordinate
change or a quotient construction.
-/

namespace MvPolynomial.NoetherNormalization

universe u

variable {R : Type u} [CommSemiring R]
variable {n : ℕ}

/-- A choice of weights, normalized to one at the last coordinate, that dominates the pairwise
coordinate spread of the support of a multivariate polynomial. -/
@[stacks 051N "dominating weights for polynomial support"]
def DominatingWeights (g : MvPolynomial (Fin (n + 1)) R) (e : Fin n → ℕ) : Prop :=
  g.support.Nonempty ∧ Finsupp.tailDominates (Finsupp.pairSpread g.support) (Fin.snoc e 1)

namespace DominatingWeights

end DominatingWeights

end MvPolynomial.NoetherNormalization
