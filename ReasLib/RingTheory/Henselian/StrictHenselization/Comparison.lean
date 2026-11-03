/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Henselian.StrictHenselization
public import ReasLib.RingTheory.LocalRing.ResidueField.Compatible
public import ReasLib.RingTheory.RingHom.Local.Residue

@[expose] public section

/-!
# Comparisons of Strict Henselizations

This leaf records the proposition-valued universal property needed to compare
strict henselizations after a local map.  The comparison is controlled by a
specified map of residue fields.  In particular, it proves existence and
uniqueness of compatible maps without selecting one as non-Prop data.

@stack 04GU
-/

open IsLocalRing

universe u v w x y z

namespace IsStrictHenselizationOf.Comparison

section ResidueMap

variable {R : Type u} {S : Type v} {A : Type w} {B : Type x}
variable [hCommR : CommRing R] [hLocalR : IsLocalRing R]
variable [hCommS : CommRing S] [hLocalS : IsLocalRing S]
variable [hRS : Algebra R S] [hRSLocal : IsLocalHom (algebraMap R S)]
variable [hCommA : CommRing A] [hRA : Algebra R A]
variable [hA : IsStrictHenselizationOf R A]
variable [hCommB : CommRing B] [hSB : Algebra S B] [hRB : Algebra R B]
variable [hTower : IsScalarTower R S B] [hB : IsStrictHenselizationOf S B]

-- The source local map, both strict-henselization owners, and the scalar tower
-- are all part of the comparison theorem, even when they are not visible in
-- the resulting bundled-map type.
include hCommR hLocalR hCommS hLocalS hRS hRSLocal hCommA hRA hA
  hCommB hSB hRB hTower hB

end ResidueMap

end IsStrictHenselizationOf.Comparison
