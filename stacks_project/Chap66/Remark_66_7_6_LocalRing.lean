/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Etale.LocalProperty
public import ReasLib.AlgebraicGeometry.Scheme.GermProperty.LocalRing
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.LocalRingProperty
import StacksCheckRecall

@[expose] public section

universe u

/- Remark 66.7.6: stalkwise construction from an invariant property of local rings. -/

#check (AlgebraicGeometry.GermProperty.ofLocalRing :
  (∀ (R : Type u) [CommRing R] [IsLocalRing R], Prop) →
    AlgebraicGeometry.GermProperty.{u})

