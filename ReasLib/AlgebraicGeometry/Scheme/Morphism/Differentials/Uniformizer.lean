/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Differentials.Stalk
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.MorphismDifferentials
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberDimension
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ResidueField.Closure
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.Basic

/-!
# Relative differentials, fibre dimension and residue fields

This module brings together relative differentials of ringed-space morphisms
and the description of their stalks by Kähler differentials. It also reexports
local fibre dimension, relative algebraic and separable closures of residue
fields over a field, and the basic API for smooth morphisms.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry.RingedSpace.Hom
open TopCat.Sheaf.RelativeDifferentials.Stalk
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom
