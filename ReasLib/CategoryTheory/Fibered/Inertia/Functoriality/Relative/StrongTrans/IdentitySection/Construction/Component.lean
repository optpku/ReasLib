/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.Relative.Pseudofunctor.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Section.Construction
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

import Mathlib.Tactic.CrossRefAttribute

/-!
# Component and naturality data for the pseudo-comma identity section

This leaf owns the public objectwise comparison and its naturality/verticality data.  The
private coherence obligations needed to package these comparisons as a `StrongTrans` live in
`Construction.StrongTrans`.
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

namespace identitySection.naturalityIso

end identitySection.naturalityIso

end pseudoComma
end RelativeInertia

end

end BasedCategory
end CategoryTheory
