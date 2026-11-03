/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Basis.LocalRing
public import ReasLib.RingTheory.Henselian.FaithfullyFlat
public import ReasLib.RingTheory.Henselian.Henselization
public import ReasLib.RingTheory.Henselian.StrictHenselization
public import ReasLib.RingTheory.Henselian.StrictHenselization.Composition
public import ReasLib.RingTheory.Henselian.FormallyEtale
public import ReasLib.RingTheory.RingHom.FormallyEtale.QuotientPow
import Mathlib.Tactic.CrossRefAttribute

/-!
# Artinian quotients of henselizations

This file records maximal-ideal-power comparisons for henselizations and the compatible bases of
the corresponding quotients of a strict henselization.

@stack 07QM
-/

@[expose] public section

noncomputable section

open IsLocalRing

universe u

namespace IsHenselizationOf

variable {R S : Type u} [CommRing R] [IsLocalRing R]
variable [CommRing S] [Algebra R S] [IsHenselizationOf R S]

end IsHenselizationOf

namespace IsStrictHenselizationOf

variable {R S : Type u} [CommRing R] [IsLocalRing R]
variable [CommRing S] [Algebra R S] [IsStrictHenselizationOf R S]

section Tower

variable {Rh : Type u} [CommRing Rh] [Algebra R Rh] [IsHenselizationOf R Rh]
variable [Algebra Rh S] [IsScalarTower R Rh S] [IsStrictHenselizationOf Rh S]

end Tower

end IsStrictHenselizationOf
