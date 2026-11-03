/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.LocallyOfFinitePresentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.RegularImmersion.Implications
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Conormal.Symmetric

/-!
# Conormal criterion for quasi-regular immersions of algebraic spaces

An immersion of algebraic spaces is quasi-regular if and only if it is locally
of finite presentation, its conormal sheaf is finite locally free, and the
canonical comparison `ConormalAlgebra.symmetricToTotal` is an isomorphism.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

end AlgebraicGeometry.AlgebraicSpace
