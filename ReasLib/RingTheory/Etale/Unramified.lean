/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.RingHom.Etale
public import ReasLib.RingTheory.Unramified.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Etale Algebras and G-Unramifiedness

This leaf presents Mathlib's canonical `Algebra.Etale` class in terms of the
finite-presentation refinement `Algebra.GUnramified`.
-/

@[expose] public section

universe u v

namespace Algebra.Etale

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

end Algebra.Etale
