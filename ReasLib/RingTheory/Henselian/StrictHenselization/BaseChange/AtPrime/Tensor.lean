/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Henselian.StrictHenselization.BaseChange.Tensor
public import ReasLib.RingTheory.Localization.AtPrime.ResidueField

@[expose] public section

/-!
# At-prime specialization of strict-henselization tensor base change

This leaf is only the localization adapter for the neutral
`IsStrictHenselizationOf.BaseChange.Tensor` owner.  It keeps the source
statement's ideal-level residue-field hypothesis while exposing the same
explicit comparison and named carrier/algebra.  No chapter is imported and no
localization algebra instance is installed by this wrapper.

@stack 0C2Z
-/

universe u v w x y

namespace IsStrictHenselizationOf.BaseChange.AtPrime.Tensor

variable {R : Type u} {S : Type v} {Rph : Type w} {Rpsh : Type x} {Sqh : Type y}
variable [CommRing R] [CommRing S] [Algebra R S]
variable (p : Ideal R) [p.IsPrime]
variable (q : Ideal S) [q.IsPrime] [q.LiesOver p]
variable [Algebra (Localization.AtPrime p) (Localization.AtPrime q)]
variable [hAtPrimeAlgebra : IsScalarTower R (Localization.AtPrime p) (Localization.AtPrime q)]
variable [hLocalAtPrime : IsLocalHom
  (algebraMap (Localization.AtPrime p) (Localization.AtPrime q))]
variable [CommRing Rph]
variable [Algebra (Localization.AtPrime p) Rph]
variable [hRph : IsHenselizationOf (Localization.AtPrime p) Rph]
variable [CommRing Rpsh] [Algebra Rph Rpsh]
variable [hRpsh : IsStrictHenselizationOf Rph Rpsh]
variable [CommRing Sqh] [Algebra (Localization.AtPrime q) Sqh]
variable [hSqh : IsHenselizationOf (Localization.AtPrime q) Sqh]
variable [Algebra (Localization.AtPrime p) Sqh]
variable [hTower :
  IsScalarTower (Localization.AtPrime p) (Localization.AtPrime q) Sqh]

end IsStrictHenselizationOf.BaseChange.AtPrime.Tensor
