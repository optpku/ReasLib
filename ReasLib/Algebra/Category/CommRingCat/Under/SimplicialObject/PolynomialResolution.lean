/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Polynomial.FiniteType
public import ReasLib.Algebra.Category.CommRingCat.Under.SimplicialObject.Augmentation
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Finite-type polynomial simplicial resolutions

Finite-type algebras over Noetherian rings admit simplicial resolutions by finite-type
polynomial algebras with trivial Kan fibrations as augmentations.
-/

@[expose] public section

open CategoryTheory
open SSet.modelCategoryQuillen

universe u

namespace CommRingCat.Under

end CommRingCat.Under
