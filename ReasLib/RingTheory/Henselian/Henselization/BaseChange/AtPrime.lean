/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Henselian.Henselization
public import ReasLib.RingTheory.Localization.AtPrime.LocalTarget

@[expose] public section

/-!
# At-prime base change of henselizations

This leaf records the reusable tensor-product and localization data used when
a henselization of `Localization.AtPrime p` is compared with a henselization of
`Localization.AtPrime q` above it.
The comparison is always explicit: no map is selected from the henselization
universal property.  Tensor-product and local-target constructions delegate
to their neutral ReasLib owners.

@stack 08HU
-/

universe u v w x

namespace IsHenselizationOf.BaseChange.AtPrime.Tensor

variable {R : Type u} {S : Type v} {Rh : Type w} {Sh : Type x}
variable [CommRing R] [CommRing S] [CommRing Rh] [CommRing Sh]
variable [Algebra R S] [Algebra R Rh] [Algebra R Sh]
variable (p : Ideal R) [p.IsPrime]
variable (q : Ideal S) [q.IsPrime] [hLiesOver : q.LiesOver p]
variable [Algebra (Localization.AtPrime p) Rh]
variable [hRh : IsHenselizationOf (Localization.AtPrime p) Rh]
variable [Algebra (Localization.AtPrime p) Sh]
variable [Algebra (Localization.AtPrime q) Sh]
variable [hSh : IsHenselizationOf (Localization.AtPrime q) Sh]
variable [Algebra (Localization.AtPrime p) (Localization.AtPrime q)]
variable [hAtPrimeAlgebra : IsScalarTower R (Localization.AtPrime p) (Localization.AtPrime q)]
variable [hTowerRRh : IsScalarTower R (Localization.AtPrime p) Rh]
variable [hTowerRSh : IsScalarTower R (Localization.AtPrime p) Sh]
variable [hTowerRpSqSh :
  IsScalarTower (Localization.AtPrime p) (Localization.AtPrime q) Sh]

end IsHenselizationOf.BaseChange.AtPrime.Tensor
