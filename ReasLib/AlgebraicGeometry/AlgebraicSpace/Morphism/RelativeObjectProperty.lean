/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.RelativeConditions
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.VeryReasonable

/-!
# Relative object properties

A morphism has relative object property `P` when every scheme-base-change apex has
property `P`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- A morphism `f : X ⟶ Y` is relatively `P` if every scheme-base-change apex has `P`. -/
@[mk_iff]
class IsRelatively {S : Scheme.{u}} (P : ObjectProperty (AlgebraicSpace S))
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) : Prop where
  /-- The apex of a scheme-base-change pullback square has property `P`. -/
  of_isPullback {T : Over S} {W : AlgebraicSpace S} {g : ofOver T ⟶ Y}
    {pT : W ⟶ ofOver T} {pX : W ⟶ X} : IsPullback pT pX g f → P W

namespace IsRelatively

end IsRelatively

end AlgebraicGeometry.AlgebraicSpace
