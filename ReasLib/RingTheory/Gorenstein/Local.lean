/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.LocalProperties.InjectiveDimension

/-!
# Gorenstein local rings

A commutative local ring is Gorenstein if it is Noetherian and has finite
injective dimension as a module over itself. The class `IsGorensteinLocalRing`
packages these conditions and provides an `IsNoetherianRing` instance.
-/

@[expose] public section

universe u

/-- A commutative local ring is Gorenstein if it is Noetherian and has finite injective
dimension as a module over itself. -/
class IsGorensteinLocalRing (R : Type u) [CommRing R] [IsLocalRing R] : Prop where
  /-- A Gorenstein local ring is Noetherian. -/
  isNoetherian : IsNoetherianRing R
  /-- The ring has finite injective dimension as a module over itself. -/
  finiteSelfInjectiveDimension :
    CategoryTheory.injectiveDimension (ModuleCat.of R R) ≠ ⊤

namespace IsGorensteinLocalRing

variable (R : Type u) [CommRing R] [IsLocalRing R]

/-- A Gorenstein local ring carries its canonical Noetherian-ring instance. -/
instance instIsNoetherianRing [h : IsGorensteinLocalRing R] : IsNoetherianRing R :=
  h.isNoetherian

end IsGorensteinLocalRing
