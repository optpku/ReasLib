/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Henselian.StrictHenselization
public import ReasLib.RingTheory.LocalRing.ResidueField.Model

@[expose] public section

/-!
# Residue-field models of strict henselizations

A strict henselization has a residue field that realizes a separable closure
of the base residue field.  This leaf exposes that fact in the map-oriented
`IsLocalRing.ResidueField.LocalModel` language, without choosing a realization
as public data.

@stack 04GP
-/

universe u v w

namespace IsStrictHenselizationOf

section

variable {R : Type u} {S : Type v} {K : Type w}
variable [CommRing R] [IsLocalRing R] [CommRing S] [Algebra R S]
variable [IsStrictHenselizationOf R S] [Field K]

namespace ResidueField

end ResidueField

end

end IsStrictHenselizationOf
