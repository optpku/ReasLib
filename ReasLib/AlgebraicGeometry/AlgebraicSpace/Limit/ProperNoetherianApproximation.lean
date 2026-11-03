/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.HasLimits
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Proper
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.FinitePresentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeRealization

/-!
# Proper Noetherian approximation of morphisms of algebraic spaces

A proper morphism of algebraic spaces over `Spec ℤ`, with quasi-compact
quasi-separated target, may be realized as a directed inverse limit of proper
morphisms of finite presentation, with affine transitions on both systems and
with each target stage of finite presentation over `ℤ`.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace ProperNoetherianApproximation

end ProperNoetherianApproximation

end AlgebraicGeometry.AlgebraicSpace
