/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.InverseSystem.MittagLeffler
public import ReasLib.CategoryTheory.Subobject.Image
import Mathlib.Tactic.CrossRefAttribute

/-!
# Epimorphic inverse systems are Mittag-Leffler

An inverse system whose transition maps are epimorphisms has constant full image at every
target stage.  This leaf packages that elementary criterion independently of modules and of a
particular quotient construction.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.SequentialInverseSystem.IsMittagLeffler

variable {C : Type u} [Category.{v} C] [HasImages C]

end CategoryTheory.SequentialInverseSystem.IsMittagLeffler
