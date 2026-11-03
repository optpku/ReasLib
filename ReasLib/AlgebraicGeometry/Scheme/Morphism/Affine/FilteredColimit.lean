/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.UniversalHomeomorphism.Properties

/-!
# Affine spectrum morphisms from filtered colimits

This module records inheritance properties of affine spectrum morphisms under filtered
colimits of commutative algebras over a fixed base ring.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CommRingCat

universe u v

namespace AlgebraicGeometry

namespace UniversalHomeomorphism

variable {J : Type v} [SmallCategory J] [IsFiltered J]
variable {A : Type u} [CommRing A]

end UniversalHomeomorphism

namespace UniversallyClosed

variable {J : Type v} [SmallCategory J] [IsFiltered J]
variable {A : Type u} [CommRing A]

end UniversallyClosed

end AlgebraicGeometry
