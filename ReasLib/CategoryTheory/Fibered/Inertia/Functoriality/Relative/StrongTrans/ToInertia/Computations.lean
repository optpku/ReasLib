/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.Relative.StrongTrans.ToInertia.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.Relative.ToInertia.Computations

import Mathlib.Tactic.CrossRefAttribute

/-!
# Computations for the relative-to-absolute inertia strong transformation

This leaf exposes its canonical component and naturality owners together with objectwise
forward and inverse readouts.
-/

@[expose] public section

universe u v u₁ v₁

namespace CategoryTheory
namespace BasedCategory

open Bicategory
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

noncomputable section

namespace RelativeInertia
namespace pseudoComma

namespace toInertia.strongTrans

end toInertia.strongTrans

end pseudoComma
end RelativeInertia

end

end BasedCategory
end CategoryTheory
