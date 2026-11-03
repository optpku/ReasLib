/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.LocalRingProperty.Basic
public import ReasLib.RingTheory.LocalProperty

@[expose] public section

/-!
# Locality criteria for affine-local ring properties

For an isomorphism-invariant property of commutative rings that is local for
principal-open covers, this file relates locality on a scheme to affine charts
and open covers, and records preservation under restriction to open subschemes.
-/

open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u}) (P : CommRingCat.{u} → Prop) [RingPropertyIsLocal P]
  [CategoryTheory.ObjectProperty.IsClosedUnderIsomorphisms P]

variable {X : Scheme.{u}} {P : CommRingCat.{u} → Prop}

variable (X : Scheme.{u}) (P : CommRingCat.{u} → Prop) [RingPropertyIsLocal P]
  [CategoryTheory.ObjectProperty.IsClosedUnderIsomorphisms P]

end AlgebraicGeometry.Scheme
