/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Noetherian.Characterization
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry

universe u

variable (X : Scheme.{u}) (R : CommRingCat.{u})

/- Definition 111.36.5 (1): a scheme is locally Noetherian if and only if every point has
an affine open neighbourhood whose coordinate ring is Noetherian. -/

#check (AlgebraicGeometry.IsLocallyNoetherian X : Prop)

/- Companion check: for an affine scheme `Spec R`, local Noetherianity is equivalent to the
ring `R` being Noetherian. -/
#check (AlgebraicGeometry.isLocallyNoetherian_Spec :
  AlgebraicGeometry.IsLocallyNoetherian (Spec R) ↔ IsNoetherianRing R)

/- Definition 111.36.5 (2): a scheme is Noetherian if it is locally Noetherian and
quasi-compact, equivalently compact with Noetherian section rings on every affine open. -/

#check (AlgebraicGeometry.IsNoetherian X : Prop)

/- Companion check: the canonical scheme-level characterization of Noetherian schemes is local
Noetherianity together with quasi-compactness. -/
#check (AlgebraicGeometry.isNoetherian_iff X :
  AlgebraicGeometry.IsNoetherian X ↔ AlgebraicGeometry.IsLocallyNoetherian X ∧ CompactSpace X)
