/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Gorenstein

@[expose] public section

universe u

#check
  (IsGorensteinLocalRing :
    (R : Type u) → [CommRing R] → [IsLocalRing R] → Prop)

#check
  (IsGorensteinLocalRing.instIsNoetherianRing :
    (R : Type u) → [CommRing R] → [IsLocalRing R] →
      [IsGorensteinLocalRing R] → IsNoetherianRing R)

#check
  (AlgebraicGeometry.Scheme.Gorenstein : AlgebraicGeometry.Scheme.{u} → Prop)

#check
  (AlgebraicGeometry.Scheme.Gorenstein.instIsLocallyNoetherian :
    (X : AlgebraicGeometry.Scheme.{u}) →
      [AlgebraicGeometry.Scheme.Gorenstein X] →
        AlgebraicGeometry.IsLocallyNoetherian X)

