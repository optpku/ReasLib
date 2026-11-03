/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Differentials.Stalk
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.IdealStalk
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ClosedImmersion.Criteria
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.SourceLocus
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Unramified.Diagonal
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Unramified.LocalCriterion
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pointwise characterizations of unramified morphisms

This file characterizes unramifiedness at a point through relative differentials, affine
closed-immersion presentations, and the diagonal morphism.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open TopCat.Sheaf.RelativeDifferentials.Stalk
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom
