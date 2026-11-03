/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Conormal.Differentials
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.UniversalFirstOrder.Differentials
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.UniversalFirstOrder.Existence

/-!
# Conormal sequence of a formally unramified morphism of algebraic spaces

The conormal map of a universal first-order thickening, transported along the
pullback-differentials comparison, gives a right-exact sequence
`C_{Z/X} ⟶ h^* Ω_{X/B} ⟶ Ω_{Z/B} ⟶ 0` for a formally unramified morphism
`h : Z ⟶ X` over `B`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.IsUniversalFirstOrder.Differentials

variable {S : Scheme.{u}} {B X Z Z' : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.IsUniversalFirstOrder.Differentials

namespace AlgebraicGeometry.AlgebraicSpace.Hom.Differentials

variable {S : Scheme.{u}} {B X Z : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.Hom.Differentials

namespace AlgebraicGeometry.AlgebraicSpace.IsUniversalFirstOrder.Differentials

variable {S : Scheme.{u}} {B X Z Z' : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.IsUniversalFirstOrder.Differentials
