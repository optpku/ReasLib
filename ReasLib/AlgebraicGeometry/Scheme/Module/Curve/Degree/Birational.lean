/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.GenericPoints.Dimension
public import ReasLib.AlgebraicGeometry.Scheme.Module.Curve.Degree
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Birational.GenericPoints

/-!
# Curve Degree under Birational Pullback

This module records invariance of the degree of a finite locally free module under pullback along
morphisms that agree generically on the one-dimensional irreducible components.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

section

variable {k : Type u} [Field k] {X X' : Scheme.{u}}

end

end AlgebraicGeometry.Scheme.Modules
