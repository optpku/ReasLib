/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.Relative.StrongTrans.Forget.Construction

import Mathlib.Tactic.CrossRefAttribute

/-!
# Computations for the pseudo-comma relative-inertia forgetful transformation
-/

@[expose] public section

universe u v vS w

namespace CategoryTheory
namespace BasedCategory

open Bicategory
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

noncomputable section

namespace RelativeInertia
namespace pseudoComma

namespace forget.naturalityIso

end forget.naturalityIso

namespace forget.strongTrans

end forget.strongTrans

end pseudoComma
end RelativeInertia

end

end BasedCategory
end CategoryTheory
