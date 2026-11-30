/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Henselian.StrictHenselization
public import ReasLib.RingTheory.Localization.AtPrime.LocalTarget
public import ReasLib.RingTheory.RingHom.Local.Residue

@[expose] public section

/-!
# At-prime base change of strict henselizations

This leaf places the strict-henselization conclusion over the neutral
at-prime local-target construction.  A comparison map is explicit input:
the module records no chosen comparison and introduces no global algebra
instance for the localized tensor product.

@stack 08HV
-/

universe u v w x

namespace IsStrictHenselizationOf.BaseChange.AtPrime.Tensor

open IsLocalRing

variable {R : Type u} {S : Type v} {Rsh : Type w} {Ssh : Type x}
variable [CommRing R] [CommRing S] [CommRing Rsh] [CommRing Ssh]
variable [Algebra R S] [Algebra R Rsh] [Algebra R Ssh]
variable (p : Ideal R) [p.IsPrime]
variable (q : Ideal S) [q.IsPrime] [hLiesOver : q.LiesOver p]
variable [Algebra (Localization.AtPrime p) Rsh]
variable [hRsh : IsStrictHenselizationOf (Localization.AtPrime p) Rsh]
variable [Algebra (Localization.AtPrime p) Ssh]
variable [Algebra (Localization.AtPrime q) Ssh]
variable [hSsh : IsStrictHenselizationOf (Localization.AtPrime q) Ssh]
variable [Algebra (Localization.AtPrime p) (Localization.AtPrime q)]
variable [hAtPrimeAlgebra : IsScalarTower R (Localization.AtPrime p) (Localization.AtPrime q)]
variable [hTowerRRsh : IsScalarTower R (Localization.AtPrime p) Rsh]
variable [hTowerRSsh : IsScalarTower R (Localization.AtPrime p) Ssh]
variable [hTowerRpSqSsh :
  IsScalarTower (Localization.AtPrime p) (Localization.AtPrime q) Ssh]

end IsStrictHenselizationOf.BaseChange.AtPrime.Tensor
