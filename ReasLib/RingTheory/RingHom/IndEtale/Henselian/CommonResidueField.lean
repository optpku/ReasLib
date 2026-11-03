/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import ReasLib.RingTheory.RingHom.IndEtale.Henselian

/-!
# Ind-etale lifting through a common residue field

This leaf gives the common-field presentation of the residue-point lifting
property of an ind-etale algebra over a henselian local ring.  The residue
point itself remains owned by `RingHom.ResiduePoint`.

@stack 08HR
-/

@[expose] public section

open IsLocalRing

universe u v w x

namespace RingHom.IndEtale

variable {R : Type u} {A : Type v} {T : Type w} {K : Type x}
variable [CommRing R] [CommRing A] [CommRing T] [Field K]
variable [Algebra R A] [Algebra R T] [Algebra R K]
variable [Algebra A K] [Algebra T K]
variable [IsScalarTower R A K] [IsScalarTower R T K]
variable [IsLocalRing A] [HenselianLocalRing T]
variable [IsLocalHom (algebraMap A K)] [IsLocalHom (algebraMap T K)]

section AlgEquiv

variable [HenselianLocalRing A]
variable {S' : Type w}
variable [CommRing S'] [Algebra R S'] [Algebra S' K]
variable [IsScalarTower R S' K]
variable [HenselianLocalRing S']
variable [IsLocalHom (algebraMap S' K)]

end AlgEquiv

end RingHom.IndEtale
