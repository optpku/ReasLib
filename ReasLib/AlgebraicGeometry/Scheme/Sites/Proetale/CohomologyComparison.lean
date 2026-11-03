/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.CategoryTheory.IsomorphismClasses
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.SmallToBigAbelianComparison
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.Abelian
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.Injective
public import ReasLib.AlgebraicGeometry.Scheme.ProEtale.DerivedSections

/-!
# Cohomology on big and small pro-étale sites

Derived abelian cohomology on the big pro-étale site agrees with cohomology
on a small pro-étale site after the corresponding inverse image.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme
open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ProEt

end AlgebraicGeometry.Scheme.ProEt
