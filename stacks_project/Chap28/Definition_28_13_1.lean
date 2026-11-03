/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Normal.Nagata.Basic
import StacksCheckRecall

@[expose] public section

open scoped AlgebraicGeometry

universe u

/-!
# Definition 28.13.1

The reusable scheme-level Japanese, universally Japanese, and Nagata owners
live in `ReasLib.AlgebraicGeometry.Scheme.Normal.Nagata.Basic`.
-/

/- Definition 28.13.1: Japanese, universally Japanese, and Nagata schemes. -/
@[stacks 033S] #check
  (@AlgebraicGeometry.Scheme.IsJapanese :
    ∀ (X : AlgebraicGeometry.Scheme.{u}) [AlgebraicGeometry.IsIntegral X], Prop)
#check (AlgebraicGeometry.Scheme.UniversallyJapanese : AlgebraicGeometry.Scheme.{u} → Prop)
#check (AlgebraicGeometry.Scheme.Nagata : AlgebraicGeometry.Scheme.{u} → Prop)

#check (@AlgebraicGeometry.IsIntegral.component_integral :
  ∀ (X : AlgebraicGeometry.Scheme.{u}) (h_integral : AlgebraicGeometry.IsIntegral X)
    (U : X.Opens) (hU : Nonempty U), IsDomain Γ(X, U))

#check (@AlgebraicGeometry.Scheme.affineOpenSectionsIsN2Ring :
  ∀ (X : AlgebraicGeometry.Scheme.{u}) (h_integral : AlgebraicGeometry.IsIntegral X)
    (U : X.affineOpens) (hU : Nonempty U), Prop)

