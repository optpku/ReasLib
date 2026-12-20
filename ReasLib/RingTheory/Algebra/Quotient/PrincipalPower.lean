/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Localization.Away.Basic
public import ReasLib.LinearAlgebra.QuotientByIdeal.Mapped
public import ReasLib.RingTheory.Ideal.Principal

/-!
# Principal-power quotients of algebras

This file owns the quotient `A / π^n A` for an `R`-algebra `A`, its
functorial maps, and the canonical comparison from the square thickening to
the first-order thickening.  It replaces repeated local quotient and scalar
tower instances in principal-thickening arguments.
-/

@[expose] public section

noncomputable section

open scoped PrincipalIdeal

universe u v w x

namespace Algebra

variable (R : Type u) (A : Type v) [CommRing R] [CommRing A] [Algebra R A]

/-- The quotient `A / π^n A`, formed by extending the principal-power ideal from the base. -/
@[stacks 07CP "principal-power quotient"]
abbrev PrincipalQuotient (π : R) (n : ℕ) :=
  A ⧸ Ideal.map (algebraMap R A) (principalPowerIdeal π n)

end Algebra

namespace Algebra.PrincipalQuotient

variable {R : Type u} {A : Type v} {B : Type w}
variable [CommRing R] [CommRing A] [CommRing B]
variable [Algebra R A] [Algebra R B]

/-- The canonical algebra map from an algebra to its principal-power quotient. -/
@[stacks 07CP "principal-power quotient projection"]
def mk (π : R) (n : ℕ) :
    A →ₐ[R] Algebra.PrincipalQuotient R A π n :=
  Ideal.Quotient.mkₐ R _

namespace Square

end Square

namespace FirstOrder

variable {C : Type w} [CommRing C]
variable (π : R) [Algebra (R ⧸ principalPowerIdeal π 2) C]

/-- The image in `C` of the first-order ideal inside `R / π²R`. -/
@[stacks 07CP "first-order ideal over a principal square quotient"]
abbrev ideal : Ideal C :=
  Ideal.map (algebraMap (R ⧸ principalPowerIdeal π 2) C)
    (principalIdeal (Ideal.Quotient.mk (principalPowerIdeal π 2) π))

end FirstOrder

end Algebra.PrincipalQuotient
