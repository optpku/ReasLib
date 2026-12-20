/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Normal.Nagata.Basic

@[expose] public section

/-!
# Associated-prime formulations of Japanese schemes

This module records the locally Noetherian stalkwise and unrestricted affine
associated-prime Japanese conditions, and the bridge from the affine condition
to the integral affine-local `Scheme.IsJapanese` predicate.
-/

open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

/-- A scheme satisfies the stalkwise associated-prime Japanese condition when
it is locally Noetherian and every associated-prime quotient of every stalk is
`N-2`. -/
def IsJapaneseAtStalkAssociatedPrimes (X : Scheme.{u}) : Prop :=
  IsLocallyNoetherian X ∧
    ∀ (x : X) (p : PrimeSpectrum (X.presheaf.stalk x)),
      IsAssociatedPrime p.asIdeal (X.presheaf.stalk x) →
        IsN2Ring (X.presheaf.stalk x ⧸ p.asIdeal)

/-- A scheme satisfies the affine associated-prime Japanese condition when every
associated-prime quotient of every affine section ring is `N-2`. -/
@[stacks 033T]
def IsJapaneseAtAffineAssociatedPrimes (X : Scheme.{u}) : Prop :=
  ∀ (U : X.affineOpens) (p : PrimeSpectrum (Γ(X, U))),
    IsAssociatedPrime p.asIdeal (Γ(X, U)) →
      IsN2Ring (Γ(X, U) ⧸ p.asIdeal)

namespace IsJapaneseAtAffineAssociatedPrimes

end IsJapaneseAtAffineAssociatedPrimes

variable (X : Scheme.{u}) [IsIntegral X]

variable {X : Scheme.{u}} [IsIntegral X]

end AlgebraicGeometry.Scheme
