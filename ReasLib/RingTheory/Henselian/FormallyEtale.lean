/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Henselian.Henselization
public import ReasLib.RingTheory.Henselian.StrictHenselization
public import ReasLib.RingTheory.RingHom.IndEtale.FormallyEtale
public import ReasLib.RingTheory.Smooth.Adic.Topology
import Mathlib.Tactic.CrossRefAttribute

/-!
# Formal etaleness of henselization maps

The structural maps of henselizations and strict henselizations are ind-etale. This leaf records
their formal-etale and adic formal-smooth consequences.

@stack 07QN
-/

@[expose] public section

open IsLocalRing

universe u v

namespace IsHenselizationOf

variable {R : Type u} {S : Type v} [CommRing R] [IsLocalRing R]
variable [CommRing S] [Algebra R S] [IsHenselizationOf R S]

end IsHenselizationOf

namespace IsStrictHenselizationOf

variable {R : Type u} {S : Type v} [CommRing R] [IsLocalRing R]
variable [CommRing S] [Algebra R S] [IsStrictHenselizationOf R S]

end IsStrictHenselizationOf
