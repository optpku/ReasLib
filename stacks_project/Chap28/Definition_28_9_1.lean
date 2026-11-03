/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Regular
import StacksCheckRecall

/-!
# Definition 28.9.1

A scheme is regular if its points admit affine open neighborhoods whose rings of sections are
Noetherian regular rings.

@stack 02IS
-/

@[expose] public section

open scoped AlgebraicGeometry

universe u

/- Definition 28.9.1

A scheme is regular, or nonsingular, if every point admits an affine open neighborhood whose ring
of sections is Noetherian and regular.
-/
@[stacks 02IS] #check
  (AlgebraicGeometry.Scheme.Regular : AlgebraicGeometry.Scheme.{u} → Prop)

#check
  (AlgebraicGeometry.Scheme.instIsLocallyNoetherianOfRegular :
    (X : AlgebraicGeometry.Scheme.{u}) → [AlgebraicGeometry.Scheme.Regular X] →
      AlgebraicGeometry.IsLocallyNoetherian X)

