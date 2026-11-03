/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.DirectImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine

/-!
# Finite locally free morphisms of algebraic spaces

A morphism of algebraic spaces is finite locally free when it is affine and the
direct image of its structure sheaf is a finite locally free module on the target.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace FiniteLocallyFree

end FiniteLocallyFree

end AlgebraicGeometry.AlgebraicSpace
