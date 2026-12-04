/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Properties
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Restriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.FlatOver
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Open.InverseImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Open.SchemeTheoreticDensity
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.LocallyOfFinitePresentation

/-!
# Module sheaves and dense opens in algebraic spaces

This module re-exports the small étale module framework for finite presentation questions
on dense open subspaces. Its imports cover module properties, restriction and relative
flatness, together with inverse images of opens, scheme-theoretic density and morphisms
locally of finite presentation.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.AlgebraicSpace.SmallEtale.Modules

end AlgebraicGeometry.AlgebraicSpace.SmallEtale.Modules
