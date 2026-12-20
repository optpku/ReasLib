/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import ReasLib.Algebra.Homology.CochainDGAlgebra.DegreeZero.Functor
public import ReasLib.CategoryTheory.InverseSystem.Sequential
public import ReasLib.CategoryTheory.Pro.Sequential.Presentation
import Mathlib.Tactic.CrossRefAttribute

/-!
# The ideal-power quotient DGA system

For a commutative ring `R` and an ideal `I`, this file packages the positive ideal-power
quotients as a zero-based inverse system: stage `n` is `R / I ^ (n + 1)`.  Applying the
degree-zero functor gives the cochain-DGA system used by adic quasi-coherence.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Opposite

namespace Ideal.Power

variable {R : Type u} [CommRing R]

/-- Positive stage `n` of the ideal-power quotient tower is the `R`-algebra
`R / I ^ (n + 1)`. -/
@[stacks 0GZK "positive ideal-power quotient algebra"]
abbrev quotientAlgebra (I : Ideal R) (n : ℕ) : AlgCat.{u} R :=
  AlgCat.of R (R ⧸ I ^ (n + 1))

/-- The quotient-algebra transition from exponent `n + 2` to exponent `n + 1`. -/
@[stacks 0GZK "positive ideal-power quotient transition"]
abbrev quotientTransition (I : Ideal R) (n : ℕ) :
    quotientAlgebra I (n + 1) ⟶ quotientAlgebra I n :=
  AlgCat.ofHom
    (Ideal.Quotient.factorₐ R
      (Ideal.pow_le_pow_right (Nat.le_succ (n + 1))))

/-- The zero-based inverse system whose stage `n` is `R / I ^ (n + 1)`. -/
@[stacks 0GZK "positive ideal-power quotient inverse system"]
noncomputable abbrev quotientSystem (I : Ideal R) : ℕᵒᵖ ⥤ AlgCat.{u} R :=
  Functor.ofOpSequence (quotientTransition I)

end Ideal.Power
