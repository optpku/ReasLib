/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Abelian
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback.Differentials

/-!
# Relative differentials of a fibre product of algebraic spaces

The relative differentials of a fibre product of algebraic spaces are canonically the
direct sum of the pullbacks of the relative differentials of its two factors.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.RelativeDifferentials.Product

variable {S : Scheme.{u}} {X Y B : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.RelativeDifferentials.Product
