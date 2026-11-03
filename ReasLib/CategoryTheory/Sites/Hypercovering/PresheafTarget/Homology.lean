/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Hypercovering.PresheafTarget.LocalHypercover
public import ReasLib.CategoryTheory.Sites.Simplicial.Augmented.Homology
import Mathlib.Tactic.CrossRefAttribute

/-!
# Homology of presheaf-target hypercoverings

This leaf specializes the generic homology theorem for local hypercovers to simplicial
semi-representable augmentations.
-/

@[expose] public section

noncomputable section

universe w v u

namespace CategoryTheory.HypercoveringOf

open Limits

variable {C : Type u} [Category.{v} C]
variable (J : GrothendieckTopology C)
variable [HasSheafify J AddCommGrpCat.{max w v}]
variable {𝒢 : Cᵒᵖ ⥤ Type (max w v)}

namespace Homology

end Homology

end CategoryTheory.HypercoveringOf
