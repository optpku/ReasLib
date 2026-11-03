/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Over
public import ReasLib.Algebra.Category.Ring.Sheaf.LocallyRinged
import Mathlib.Tactic.CrossRefAttribute

/-!
# Localization of locally ringed sheaves

Restriction to the slice site over an object preserves the locally ringed condition.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace CategoryTheory.Sheaf.IsLocallyRinged

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [HasWeakSheafify J (Type (max u v))]
variable [J.HasSheafCompose (forget CommRingCat.{max u v})]

end CategoryTheory.Sheaf.IsLocallyRinged
