/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import ReasLib.CategoryTheory.Filtered.EssentiallyConstant.Transport

/-!
# Essentially constant diagrams in retract-closed full subcategories

For a retract-closed object property, essential constancy can be checked after applying the
fully faithful inclusion of its full subcategory.  The split distinguished leg makes the ambient
presentation vertex a retract of a diagram object, so retract closure is exactly the needed
hypothesis.
-/

@[expose] public section

universe vI uI vJ uJ vC uC

namespace CategoryTheory

open Limits

variable {I : Type uI} [Category.{vI} I]
  {C : Type uC} [Category.{vC} C]

namespace Limits.Cocone.IsEssentiallyConstant

end Limits.Cocone.IsEssentiallyConstant

namespace Limits.Cone.IsEssentiallyConstant

end Limits.Cone.IsEssentiallyConstant

namespace Limits.Cocone

namespace liftFullSubcategory

end liftFullSubcategory

namespace liftFullSubcategory

end liftFullSubcategory

end Limits.Cocone

namespace Limits.Cone

namespace liftFullSubcategory

end liftFullSubcategory

namespace liftFullSubcategory

end liftFullSubcategory

end Limits.Cone

namespace IsFiltered.IsEssentiallyConstant.FullSubcategory

end IsFiltered.IsEssentiallyConstant.FullSubcategory

namespace IsCofiltered.IsEssentiallyConstant.FullSubcategory

end IsCofiltered.IsEssentiallyConstant.FullSubcategory

end CategoryTheory
