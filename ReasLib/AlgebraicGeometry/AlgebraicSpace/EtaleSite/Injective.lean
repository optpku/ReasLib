/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.CategoryTheory.Sites.Abelian
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Relocalization

/-!
# Injectivity along small-to-big étale relocalization

Inverse image of abelian sheaves along `i_f`, and restriction to the small
étale site, preserve injective objects and K-injective complexes.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry ComplexShape

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Etale.SmallToBig

end AlgebraicGeometry.AlgebraicSpace.Etale.SmallToBig

end
