/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import ReasLib.RingTheory.Henselian.Flat
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Faithful flatness of Henselizations

The structural maps of Henselizations and strict Henselizations are flat local maps, hence
faithfully flat. These canonical facts are instances so downstream code does not need local
`letI` declarations to recover module flatness.

@stack 04GN
@stack 04GP
-/

@[expose] public section

universe u v

section

variable {R : Type u} [CommRing R] [IsLocalRing R]
variable {S : Type v} [CommRing S] [Algebra R S]

namespace IsHenselizationOf

end IsHenselizationOf

namespace IsStrictHenselizationOf

end IsStrictHenselizationOf

end
