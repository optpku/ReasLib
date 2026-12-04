/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.QuasiCompact
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.QuasiSeparated
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.LocallyOfFinitePresentation

/-!
# Finite presentation of scheme morphisms

This module reexports the condition that a morphism is of finite presentation
when it is locally of finite presentation, quasi-compact, and quasi-separated.
It also exposes the pointwise condition given by a finitely presented map of
coordinate rings on affine neighborhoods of a point and its image.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom.FinitePresentation

end AlgebraicGeometry.Scheme.Hom.FinitePresentation
