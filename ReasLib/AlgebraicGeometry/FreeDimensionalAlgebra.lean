/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import ReasLib.RingTheory.Algebra.FreeDimensional

/-!
# The functor of free d-dimensional algebras

The strict presheaf `FA d : Schemeᵒᵖ ⥤ Grpd` sends a scheme `T` to the groupoid of
free `d`-dimensional algebras over `Γ(T, ⊤)`. The fppf decoration on the source
is the ambient site `Scheme.fppfTopology`, not a restriction of objects.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory Opposite AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

end AlgebraicGeometry
