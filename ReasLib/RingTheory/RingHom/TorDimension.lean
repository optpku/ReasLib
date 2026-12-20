/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.RingHom
public import ReasLib.Algebra.Category.ModuleCat.Tor.Vanishing
public import ReasLib.Algebra.RingHom.ULift

/-!
# Tor dimension of ring homomorphisms

The predicates are intrinsic uniform-vanishing conditions for the ordinary
`Tor` bifunctor.  Their target module is explicit data, so downstream
statements do not need a local `Algebra` instance or a chosen derived-tensor
model.
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace RingHom

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

/-- A ring homomorphism has Tor dimension at most `d` when Tor of its target
against every source module vanishes above `d`. -/
def HasTorDimensionLE (f : R →+* S) (d : ℕ) : Prop :=
  ∀ N : ModuleCat (ULift.{max u v} R),
    CategoryTheory.ModuleCat.Tor.IsZeroAbove f.uliftMax.targetModule N d

/-- A ring homomorphism has finite Tor dimension when one uniform Tor-vanishing bound
works for its target against every source module. -/
@[stacks 067H "finite Tor dimension of a ring map"]
def HasFiniteTorDimension (f : R →+* S) : Prop :=
  ∃ d : ℕ, f.HasTorDimensionLE d

end RingHom
