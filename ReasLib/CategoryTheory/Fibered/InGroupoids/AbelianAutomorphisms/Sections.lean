/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.HomPresheaf
public import ReasLib.CategoryTheory.Fibered.InGroupoids.AbelianAutomorphisms
import Mathlib.Tactic.CrossRefAttribute

/-!
# Abelian automorphisms as commuting local sections

The intrinsic abelianity class for a category fibred in groupoids can be read on every section of
its canonical local endomorphism presheaves. This characterization is independent of a topology
or a bundled stack.
-/

@[expose] public section

universe uC vC uS vS

namespace CategoryTheory

open Opposite

namespace Functor.IsFibered.InGroupoids

variable {C : Type uC} [Category.{vC} C]
variable {S : Type uS} [Category.{vS} S]

end Functor.IsFibered.InGroupoids

end CategoryTheory
