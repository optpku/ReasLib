/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.HomFunctor

/-!
# Self-Hom functor of derived pullbacks

Derived endomorphisms form a presheaf on algebraic spaces over the base.
For a relatively perfect complex with vanishing negative fibre self-Ext on a
proper, flat, finitely presented morphism, this presheaf is represented by an
affine algebraic space of finite presentation.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite
open scoped DerivedExt

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.ModuleDerived

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

variable (f : X ⟶ Y)  [Flat f] [FinitePresentation f]

end AlgebraicGeometry.AlgebraicSpace.ModuleDerived
