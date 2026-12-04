/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.IdealPower.Submodule
public import ReasLib.Algebra.Module.IdealPower.Submodule.Tensor
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.DerivedBaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.Module.RingedSpace
public import ReasLib.AlgebraicGeometry.Scheme.Module.Tilde.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.Spec.IdealSubobject
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Difference
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.InvertiblePower.Graded
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TopSections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.RegularSection.Tensor
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.CartierTwist
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject.Pullback

/-!
# Ideal powers and Cartier twists on blowups

This module re-exports Cartier twists on blowups, the graded algebra of tensor
powers of an invertible sheaf, and canonical sections for differences of effective
Cartier divisors. Its module-theoretic imports include multiplication from a
tensor product with an ideal power onto the corresponding ideal-power submodule.
The cohomology imports provide global sections and derived affine base change.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open scoped AlgebraicGeometry TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.IsBlowup

end AlgebraicGeometry.IsBlowup
