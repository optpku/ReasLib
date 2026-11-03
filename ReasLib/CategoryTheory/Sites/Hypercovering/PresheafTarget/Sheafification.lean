/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import ReasLib.CategoryTheory.Sites.Hypercovering.PresheafTarget.LocalHypercover
import Mathlib.Tactic.CrossRefAttribute

/-!
# Sheafifying presheaf-target hypercoverings

Local surjectivity of the matching maps of a presheaf-target hypercovering passes to their
sheafifications. This leaf is the only part of the basic API that requires weak sheafification.
-/

@[expose] public section

noncomputable section

universe w v u

namespace CategoryTheory.HypercoveringOf.Sheafification

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}
variable [HasWeakSheafify J (Type (max w v))]
variable {𝒢 : Cᵒᵖ ⥤ Type (max w v)}

end CategoryTheory.HypercoveringOf.Sheafification
