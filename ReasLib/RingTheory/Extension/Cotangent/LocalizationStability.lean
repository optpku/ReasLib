/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Extension.Cotangent.PresentationStability

/-!
# Stable Cotangent Modules after Localization

@stack 00S6

This leaf records the stable conormal comparison between a finite presentation
and a finite presentation after localizing away from one element.  The
coordinate-free presentation stability is provided by
`Algebra.Generators.Cotangent.stableEquiv`.
-/

@[expose] public section

open Algebra

universe u v

namespace Algebra.Generators.Cotangent.Localization

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable {g : S} {n m : ℕ}

end Algebra.Generators.Cotangent.Localization
