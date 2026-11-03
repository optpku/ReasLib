/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Thickening.Hom
public import ReasLib.AlgebraicGeometry.AlgebraicStack.TwoFibreProduct
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Proper
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.LocallyQuasiFinite
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Unramified
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Monomorphism
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Morphism.QuasiCompact
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Morphism.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Morphism.Finite
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Closed
public import ReasLib.AlgebraicGeometry.AlgebraicStack.UniversallyInjective
public import ReasLib.AlgebraicGeometry.AlgebraicStack.UniversallyOpen
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Diagonal.FiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Morphism.QuasiCompact.Representable
public import ReasLib.AlgebraicGeometry.AlgebraicStack.UniversallyClosed.Representable
public import ReasLib.AlgebraicGeometry.AlgebraicStack.UniversallyInjective.Representable
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Finite.FiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Integral
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.ClosedImmersion.Characterization

/-!
# Relative diagonals of morphisms of thickenings

For a morphism of thickenings of algebraic stacks, each listed morphism
property holds for the relative diagonal of `f` if and only if it holds for
the relative diagonal of `f'`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack.IsThickening.Hom

variable {S : Scheme.{u}} {X X' Y Y' : GroupoidsOver S}

variable {i : X ⟶ X'} {j : Y ⟶ Y'}  
variable {f : X ⟶ Y} {f' : X' ⟶ Y'}

end AlgebraicGeometry.AlgebraicStack.IsThickening.Hom
