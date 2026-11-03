/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.RingHom.EssFiniteType
public import Mathlib.RingTheory.RingHom.Unramified
public import Mathlib.RingTheory.Unramified.Locus
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.RingHom.Local.AtPrime
public import ReasLib.RingTheory.Unramified.Basic

/-!
# Formal Unramifiedness at Prime Localizations

This leaf records pairwise local-global criteria for formal unramifiedness and
assembles the equivalent formulations into a localization TFAE.
-/

@[expose] public section

universe u v

namespace Algebra

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

end Algebra

namespace Algebra.UnramifiedAt

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]

end Algebra.UnramifiedAt
