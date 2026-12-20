/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Algebra.TensorProduct.LocalTarget
public import ReasLib.RingTheory.RingHom.Local.Map

/-!
# Prime-localization maps into a local target

This leaf owns the canonical composite `S → Localization.AtPrime q → T` when a prime `q` of an
`R`-algebra `S` lies over `p`, together with the resulting tensor-local-target
construction.  It is independent of henselizations.  Its relative-algebra
form records the precise scalar-tower compatibility required to use the map
over `R`.

@stack 08HU
-/

@[expose] public section

open scoped TensorProduct

universe u v w x

namespace Localization.AtPrime.LocalTarget

section RingMap

variable {S : Type v} {T : Type w}
variable [CommSemiring S] [Semiring T]
variable (q : Ideal S) [q.IsPrime]
variable [Algebra (Localization.AtPrime q) T]

/-- The canonical ring map `S → Localization.AtPrime q → T` into a
target equipped with a `Localization.AtPrime q`-algebra structure. -/
@[stacks 08HU "source map through a prime localization"]
noncomputable def sourceMapRingHom : S →+* T :=
  (algebraMap (Localization.AtPrime q) T).comp (algebraMap S (Localization.AtPrime q))

end RingMap

section LocalRingMap

variable {S : Type v} {T : Type w}
variable [CommSemiring S] [CommSemiring T] [IsLocalRing T]
variable (q : Ideal S) [q.IsPrime]
variable [Algebra (Localization.AtPrime q) T]
variable [hLocalTarget : IsLocalHom (algebraMap (Localization.AtPrime q) T)]

end LocalRingMap

section RelativeAlgebra

variable {R : Type u} {S : Type v} {T : Type w}
variable [CommSemiring R] [CommSemiring S] [Semiring T]
variable [Algebra R S] [Algebra R T]
variable (p : Ideal R) [p.IsPrime]
variable (q : Ideal S) [q.IsPrime] [hLiesOver : q.LiesOver p]
variable [Algebra (Localization.AtPrime p) T]
variable [Algebra (Localization.AtPrime q) T]
variable [Algebra (Localization.AtPrime p) (Localization.AtPrime q)]
variable [hAtPrimeAlgebra : IsScalarTower R (Localization.AtPrime p) (Localization.AtPrime q)]
variable [hTowerRT : IsScalarTower R (Localization.AtPrime p) T]
variable [hTowerRpSqT :
  IsScalarTower (Localization.AtPrime p) (Localization.AtPrime q) T]

end RelativeAlgebra

section RelativeLocalAlgebra

variable {R : Type u} {S : Type v} {T : Type w}
variable [CommSemiring R] [CommSemiring S] [CommSemiring T]
variable [Algebra R S] [Algebra R T]
variable (p : Ideal R) [p.IsPrime]
variable (q : Ideal S) [q.IsPrime] [hLiesOver : q.LiesOver p]
variable [Algebra (Localization.AtPrime p) T]
variable [Algebra (Localization.AtPrime q) T]
variable [Algebra (Localization.AtPrime p) (Localization.AtPrime q)]
variable [hAtPrimeAlgebra : IsScalarTower R (Localization.AtPrime p) (Localization.AtPrime q)]
variable [hTowerRT : IsScalarTower R (Localization.AtPrime p) T]
variable [hTowerRpSqT :
  IsScalarTower (Localization.AtPrime p) (Localization.AtPrime q) T]
variable [IsLocalRing T]
variable [hLocalTarget : IsLocalHom (algebraMap (Localization.AtPrime q) T)]

end RelativeLocalAlgebra

section TensorMap

variable {R : Type u} {S : Type v} {A : Type w} {T : Type x}
variable [CommSemiring R] [CommSemiring S] [Semiring A] [CommSemiring T]
variable [Algebra R S] [Algebra R A] [Algebra R T]
variable (p : Ideal R) [p.IsPrime]
variable (q : Ideal S) [q.IsPrime] [hLiesOver : q.LiesOver p]
variable [Algebra (Localization.AtPrime p) A]
variable [Algebra (Localization.AtPrime p) T]
variable [Algebra (Localization.AtPrime q) T]
variable [Algebra (Localization.AtPrime p) (Localization.AtPrime q)]
variable [hAtPrimeAlgebra : IsScalarTower R (Localization.AtPrime p) (Localization.AtPrime q)]
variable [hTowerRA : IsScalarTower R (Localization.AtPrime p) A]
variable [hTowerRT : IsScalarTower R (Localization.AtPrime p) T]
variable [hTowerRpSqT :
  IsScalarTower (Localization.AtPrime p) (Localization.AtPrime q) T]

end TensorMap

section TensorLocal

variable {R : Type u} {S : Type v} {A : Type w} {T : Type x}
variable [CommSemiring R] [CommSemiring S] [CommSemiring A] [CommSemiring T]
variable [Algebra R S] [Algebra R A] [Algebra R T]
variable (p : Ideal R) [p.IsPrime]
variable (q : Ideal S) [q.IsPrime] [hLiesOver : q.LiesOver p]
variable [Algebra (Localization.AtPrime p) A]
variable [Algebra (Localization.AtPrime p) T]
variable [Algebra (Localization.AtPrime q) T]
variable [Algebra (Localization.AtPrime p) (Localization.AtPrime q)]
variable [hAtPrimeAlgebra : IsScalarTower R (Localization.AtPrime p) (Localization.AtPrime q)]
variable [hTowerRA : IsScalarTower R (Localization.AtPrime p) A]
variable [hTowerRT : IsScalarTower R (Localization.AtPrime p) T]
variable [hTowerRpSqT :
  IsScalarTower (Localization.AtPrime p) (Localization.AtPrime q) T]

variable [IsLocalRing T]

section RightContraction

variable [hLocalTarget : IsLocalHom (algebraMap (Localization.AtPrime q) T)]

end RightContraction

end TensorLocal

end Localization.AtPrime.LocalTarget
