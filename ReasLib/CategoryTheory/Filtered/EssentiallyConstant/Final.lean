/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.CategoryTheory.Limits.Final
public import ReasLib.CategoryTheory.Filtered.EssentiallyConstant.Diagram

/-!
# Essentially constant diagrams and final functors

Presentation-wise essential constancy is invariant under restriction along a final functor.
The dual initial-functor statement is exposed alongside it so filtered and cofiltered
applications use the same API shape.
-/

@[expose] public section

universe uI vI uJ vJ uC vC

namespace CategoryTheory

namespace IsFiltered.IsEssentiallyConstant

end IsFiltered.IsEssentiallyConstant

namespace IsCofiltered.IsEssentiallyConstant

end IsCofiltered.IsEssentiallyConstant

end CategoryTheory
