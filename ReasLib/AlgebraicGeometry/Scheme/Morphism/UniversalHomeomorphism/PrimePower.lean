/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Localization.Away.Basic
public import ReasLib.RingTheory.Ideal.LocallyNilpotent
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.UniversalHomeomorphism

/-!
# Localization and locally nilpotent ideals for universal homeomorphisms

This module re-exports universal homeomorphisms of schemes and two ring-theoretic
tools: localization away from an element and locally nilpotent ideals. In the
localization the chosen element becomes invertible, and a locally nilpotent
ideal consists of elements that are individually nilpotent.
-/


@[expose] public section

universe u

namespace AlgebraicGeometry.UniversalHomeomorphism

variable {A : Type u} {B : Type u} [CommRing A] [CommRing B]

end AlgebraicGeometry.UniversalHomeomorphism
