/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.OfScheme
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient.Small
public import ReasLib.AlgebraicGeometry.AlgebraicStack.AutomorphismGroup
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Points
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Points.QuasiCompact
public import ReasLib.AlgebraicGeometry.AlgebraicStack.ResidualGerbe.Isomorphism
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Separation.Object

/-!
# Étale-local affine finite groupoid presentations of quasi-DM stacks

A quasi-DM algebraic stack with separated diagonal admits, at every point, an
étale morphism representable by algebraic spaces from a quotient stack
`[U / R]` of a groupoid scheme with affine objects and arrows and with finite,
flat, locally of finite presentation source and target.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry GroupoidAlgebraicSpace
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace existsEtaleLocalAffineFiniteGroupoidAt

end existsEtaleLocalAffineFiniteGroupoidAt

namespace existsEtaleLocalAffineFiniteGroupoidIsoAutAt

end existsEtaleLocalAffineFiniteGroupoidIsoAutAt

namespace FiniteGroupoidChart

end FiniteGroupoidChart

end AlgebraicGeometry.AlgebraicStack
