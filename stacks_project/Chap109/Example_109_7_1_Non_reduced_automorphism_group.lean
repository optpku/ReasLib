/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Curve.FatPointPushout

/-!
# A non-reduced automorphism group

Two projective lines glued along three double points in characteristic two have finitely many
automorphisms over the base field, but their automorphisms are represented by a non-reduced scheme.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Polynomial AlgebraicGeometry.FatPointPushout
open scoped AlgebraicGeometry DualNumber

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] [CharP k 2]
variable (a b c : k) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)

/- Example 109.7.1 (Non-reduced automorphism group) (1):
the affine open is the image of the two affine branches. -/

/- Example 109.7.1 (Non-reduced automorphism group) (2):
the indicated open is affine. -/

/- Example 109.7.1 (Non-reduced automorphism group) (3):
sections on the affine open form the stated equalizer. -/

/- Example 109.7.1 (Non-reduced automorphism group) (4):
translation by ε is nontrivial. -/

/- Example 109.7.1 (Non-reduced automorphism group) (5):
translation by ε is an involution. -/

/- Example 109.7.1 (Non-reduced automorphism group) (6):
translation on the three double points is an involution. -/

/- Example 109.7.1 (Non-reduced automorphism group) (7):
translation commutes with the first equalizer leg. -/

/- Example 109.7.1 (Non-reduced automorphism group) (8):
translation commutes with the second equalizer leg. -/

/- Example 109.7.1 (Non-reduced automorphism group) (9):
translation on the equalizer agrees with simultaneous translation. -/

/- Example 109.7.1 (Non-reduced automorphism group) (10):
translation on the equalizer is an involution. -/

/- Example 109.7.1 (Non-reduced automorphism group) (11):
translation on the equalizer is nontrivial. -/

/- Example 109.7.1 (Non-reduced automorphism group) (12):
translation extends to an automorphism over the dual numbers. -/

/- Example 109.7.1 (Non-reduced automorphism group) (13):
the automorphism group over the base field is finite. -/

/- Example 109.7.1 (Non-reduced automorphism group) (14):
base change does not exhaust the dual-number automorphisms. -/

/- Example 109.7.1 (Non-reduced automorphism group) (15):
the automorphism family is represented by a non-reduced scheme. -/

