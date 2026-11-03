/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.CategoryTheory.ObjectProperty.LimitsOfShape
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import ReasLib.Topology.Category.LCCat.Objects
public import ReasLib.Topology.Category.TopCat.Limits.Compact

/-!
# Finite limits of Hausdorff locally compact spaces

The defining object property of `LCCat` is stable under pullbacks, and `LCCat` has a terminal
object. Consequently the canonical full subcategory has finite limits. Compactness of a pullback
is also exposed as an instance for later covering arguments.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace LCCat.property

end LCCat.property

namespace LCCat

end LCCat
