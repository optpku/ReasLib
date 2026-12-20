/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.MvPolynomial.Fin
public import ReasLib.RingTheory.MvPolynomial.NoetherNormalization.Weights

@[expose] public section

/-!
# Additive triangular coordinate changes

This leaf records the semiring-level triangular substitution and its
last-variable leading-term API.
-/

open scoped BigOperators
open MvPolynomial

namespace MvPolynomial.NoetherNormalization

universe u

variable {R : Type u} [CommSemiring R]
variable {n : ℕ}

/-- The triangular coordinate map that adds a prescribed power of the last variable to each
non-last coordinate. -/
@[stacks 051N "additive triangular polynomial coordinate map"]
noncomputable def addShear (e : Fin n → ℕ) :
    MvPolynomial (Fin (n + 1)) R →ₐ[R] MvPolynomial (Fin (n + 1)) R :=
  MvPolynomial.aeval
    (Fin.snoc (fun i : Fin n ↦ X i.castSucc + X (Fin.last n) ^ e i) (X (Fin.last n)))

/-- View the additive triangular transform of a multivariate polynomial as a polynomial in its
last variable. -/
@[stacks 051N "last-variable polynomial after triangular substitution"]
noncomputable def lastVariablePolynomial (e : Fin n → ℕ)
    (g : MvPolynomial (Fin (n + 1)) R) : Polynomial (MvPolynomial (Fin n) R) :=
  MvPolynomial.Fin.lastVariableEquiv (A := R) n (addShear e g)

end MvPolynomial.NoetherNormalization
