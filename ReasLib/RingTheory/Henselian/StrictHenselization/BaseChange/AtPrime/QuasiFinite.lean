/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Henselian.StrictHenselization.BaseChange.AtPrime
public import ReasLib.RingTheory.Henselian.QuasiFinite
public import ReasLib.RingTheory.RingHom.Local.Residue
public import ReasLib.RingTheory.LocalRing.ResidueField.Map

@[expose] public section

/-!
# Quasi-finite at-prime base change of strict henselizations

The finite comparison statement is layered over the strict-henselization
at-prime base-change API.  Its only noncanonical datum is an explicit local
comparison map, so it neither selects a comparison from a universal property
nor installs an algebra instance globally.

@stack 05WR
-/

universe u v w x

namespace IsStrictHenselizationOf.BaseChange.AtPrime

variable {R : Type u} {S : Type v} {Rsh : Type w} {Ssh : Type x}
variable [hCommR : CommRing R] [hCommS : CommRing S]
variable [hCommRsh : CommRing Rsh] [hCommSsh : CommRing Ssh]
variable [hRS : Algebra R S] [hRRsh : Algebra R Rsh] [hRSsh : Algebra R Ssh]
variable (p : Ideal R) [hp : p.IsPrime]
variable (q : Ideal S) [hq : q.IsPrime] [hLiesOver : q.LiesOver p]
variable [hRpRsh : Algebra (Localization.AtPrime p) Rsh]
variable [hRsh : IsStrictHenselizationOf (Localization.AtPrime p) Rsh]
variable [hRpSsh : Algebra (Localization.AtPrime p) Ssh]
variable [hSqSsh : Algebra (Localization.AtPrime q) Ssh]
variable [hSsh : IsStrictHenselizationOf (Localization.AtPrime q) Ssh]
variable [hRpSq : Algebra (Localization.AtPrime p) (Localization.AtPrime q)]
variable [hAtPrimeAlgebra : IsScalarTower R (Localization.AtPrime p) (Localization.AtPrime q)]
variable [hTowerRRsh : IsScalarTower R (Localization.AtPrime p) Rsh]
variable [hTowerRSsh : IsScalarTower R (Localization.AtPrime p) Ssh]
variable [hTowerRpSqSsh :
  IsScalarTower (Localization.AtPrime p) (Localization.AtPrime q) Ssh]

include hRS hRRsh hRSsh hLiesOver hRsh hSsh hAtPrimeAlgebra
  hTowerRRsh hTowerRSsh hTowerRpSqSsh

namespace QuasiFiniteAt

end QuasiFiniteAt

end IsStrictHenselizationOf.BaseChange.AtPrime
