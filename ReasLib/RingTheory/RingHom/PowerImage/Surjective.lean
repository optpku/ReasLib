/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import ReasLib.RingTheory.RingHom.PowerImage
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Positive-power-surjective ring homomorphisms

This leaf owns the general ring-hom property that every target element has a positive power in
the source image.  Spectral consequences live in a separate `Spectrum` leaf.
-/

@[expose] public section

universe u v

namespace RingHom

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

/-- Every target element has some positive power in the image of a ring homomorphism. -/
def IsPowerSurjective (f : R →+* S) : Prop :=
  ∀ x : S, ∃ e : ℕ+, PowerImage.InRange f x e

end RingHom
