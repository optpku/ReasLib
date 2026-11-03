/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.AbelianSheaf.Injective
public import ReasLib.AlgebraicGeometry.RingedSite.Fibered.Inherited.Injective
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry FiberedCategoryOver.Groupoids
open scoped Bicategory

universe u

/- Lemma 96.17.1: direct image along a morphism of categories fibred in groupoids
preserves injective abelian sheaves and injective modules for every standard topology. -/

