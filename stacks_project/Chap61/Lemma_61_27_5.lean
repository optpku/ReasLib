/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.Derived.ConstructibleTensor
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme
open CategoryTheory CategoryTheory.DerivedCategory CategoryTheory.MonoidalCategory
  CategoryTheory.Sheaf
open scoped CategoryTheory.DerivedCategory.DerivedTensor

universe u w

-- Local declaration justification (instance diamond): Sheaf is a FullSubcategory, whose
-- inherited HasZeroMorphisms/Preadditive instances conflict with the Abelian-induced
-- structures used by DerivedCategory.Q; the complete expected type, including its
-- prerequisite binders and tensor conclusion, must elaborate under the same suppression.

end
