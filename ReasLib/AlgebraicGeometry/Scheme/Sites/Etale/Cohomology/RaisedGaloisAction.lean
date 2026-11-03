/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Galois.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.CategoryTheory.Sites.Cohomology.Objectwise
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Sites.Whiskering

/-!
# Geometric Galois cohomology with raised coefficients

Inverse image on Ext defines pullback on global cohomology with coefficients one
universe above the scheme. Geometric base change carries its pullback Galois action.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Etale
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {k : Type u} [Field k]

-- Local declaration justification (metaprogramming implementation): expose this private
-- implementation to the public pullback definition under Lean's module system.

-- Local declaration justification (metaprogramming implementation): expose this private
-- implementation to the public pullback definition under Lean's module system.

-- Local declaration justification (metaprogramming implementation): Lean's module system
-- requires access to the private generator comparison in this public definition's body.

end AlgebraicGeometry.Scheme.Etale

end
