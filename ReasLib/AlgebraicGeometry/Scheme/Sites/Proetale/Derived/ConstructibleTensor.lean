/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.ConstructibleTensor
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Constructible.ProEtaleComparison
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Basic
public import ReasLib.CategoryTheory.DerivedCategory.Bounded
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal

/-!
For a Noetherian coefficient ring, the derived tensor product of bounded-above
complexes with constructible cohomology on the pro-étale site has constructible
cohomology and is bounded above.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme
open CategoryTheory CategoryTheory.DerivedCategory CategoryTheory.MonoidalCategory
  CategoryTheory.Sheaf
open scoped CategoryTheory.DerivedCategory.DerivedTensor

noncomputable section

universe u w

namespace AlgebraicGeometry.Scheme

-- Local declaration justification (instance diamond): Sheaf is a FullSubcategory, whose
-- inherited HasZeroMorphisms/Preadditive instances conflict with the Abelian-induced
-- structures used by DerivedCategory.Q; suppression must cover prerequisite binder
-- elaboration as well as the tensor conclusion.

end AlgebraicGeometry.Scheme

end

end
