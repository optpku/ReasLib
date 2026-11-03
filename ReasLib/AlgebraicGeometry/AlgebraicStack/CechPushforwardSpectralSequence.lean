/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Basic
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Flat
public import ReasLib.AlgebraicGeometry.GroupoidsOver.LocallyOfFinitePresentation
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Cech.PushforwardSpectralSequence
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Cech.ModulePushforwardSpectralSequence
/-!
# Relative Čech spectral sequences for higher direct images

A smooth surjective 1-morphism of algebraic stacks that is representable by
algebraic spaces computes étale higher direct images of an abelian sheaf or
sheaf of modules from the relative Čech nerve. The same holds in the fppf
topology for a surjective flat morphism locally of finite presentation.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits FiberedCategoryOver.Groupoids
open scoped Bicategory Simplicial

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} {U X Y : GroupoidsOver S}

end AlgebraicGeometry.GroupoidsOver
