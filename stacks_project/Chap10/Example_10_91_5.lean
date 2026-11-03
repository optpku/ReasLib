/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.PowerSeries.Ideal
public import ReasLib.RingTheory.Flatness.MittagLeffler.Projective
import StacksCheckRecall

/-!
# Non-Mittag-Leffler modules

@stack 059U
-/

@[expose] public section

noncomputable section

universe u v

namespace Module.MittagLeffler

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

namespace PowerSeriesCounterexample

variable (k : Type u) [Field k]

/-- The quotient `k[[X]] / (X ^ n)` used in the power-series counterexamples. -/
abbrev QuotientByXPow (n : ℕ+) :=
  PowerSeries k ⧸ Ideal.span
    ({(PowerSeries.X : PowerSeries k) ^ (n : ℕ)} : Set (PowerSeries k))

/-- The product `∏ n : ℕ+, k[[X]] / (X ^ n)`. -/
abbrev Product := (n : ℕ+) → QuotientByXPow k n

/-- The sparse element whose coordinate at `2 ^ (m + 1)` is the class of `X ^ (2 ^ m)` and
whose other coordinates vanish. -/
def sparseElement : Product k := fun n =>
  @dite (QuotientByXPow k n) (∃ m : ℕ, (n : ℕ) = 2 ^ (m + 1))
    (Classical.propDecidable _)
    (fun h => Ideal.Quotient.mk _ ((PowerSeries.X : PowerSeries k) ^ (2 ^ Nat.find h)))
    (fun _ => 0)

/-- The principal ideal `(X)` of `k[[X]]`. -/
abbrev xIdeal : Ideal (PowerSeries k) :=
  Ideal.span ({(PowerSeries.X : PowerSeries k)} : Set (PowerSeries k))

/-- The direct sum `⨁ n : ℕ+, k[[X]] / (X ^ n)`. -/
abbrev DirectSum := Π₀ n : ℕ+, QuotientByXPow k n

/-- The canonical quotient operation for submodules of the direct sum. -/
local instance directSumHasQuotient :
    HasQuotient (DirectSum k) (Submodule (PowerSeries k) (DirectSum k)) :=
  @Submodule.hasQuotient (PowerSeries k) (DirectSum k) inferInstance inferInstance inferInstance

/-- The `(X)`-adic completion of `⨁ n : ℕ+, k[[X]] / (X ^ n)`. -/
abbrev Completion := AdicCompletion (xIdeal k) (DirectSum k)

end PowerSeriesCounterexample

namespace SquareZeroPair

variable (k : Type u) [Field k]

/-- The ring `k[a, b] / (a ^ 2, a * b, b ^ 2)`. -/
abbrev Ring :=
  MvPolynomial (Fin 2) k ⧸ Ideal.span
    ({(MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ 2,
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) * MvPolynomial.X 1,
      (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ 2} : Set (MvPolynomial (Fin 2) k))

/-- The class of `a` in `k[a, b] / (a ^ 2, a * b, b ^ 2)`. -/
abbrev a : Ring k := Ideal.Quotient.mk _ (MvPolynomial.X 0)

/-- The class of `b` in `k[a, b] / (a ^ 2, a * b, b ^ 2)`. -/
abbrev b : Ring k := Ideal.Quotient.mk _ (MvPolynomial.X 1)

/-- The algebra `R[T] / (a * T - b)` over `R = k[a, b] / (a ^ 2, a * b, b ^ 2)`. -/
abbrev Extension :=
  Polynomial (Ring k) ⧸ Ideal.span
    ({Polynomial.C (a k) * Polynomial.X - Polynomial.C (b k)} : Set (Polynomial (Ring k)))

/-- The quotient ring structure on `R`. -/
local instance ringCommRing : CommRing (Ring k) := Ideal.Quotient.commRing _

/-- The quotient ring structure on `R[T] / (a * T - b)`. -/
local instance extensionCommRing : CommRing (Extension k) := Ideal.Quotient.commRing _

/-- The canonical `R`-algebra structure on `R[T] / (a * T - b)`. -/
local instance extensionAlgebra : Algebra (Ring k) (Extension k) := Ideal.instAlgebraQuotient _ _

end SquareZeroPair

end Module.MittagLeffler

#print axioms Module.MittagLeffler.PowerSeriesCounterexample.sparseElement
