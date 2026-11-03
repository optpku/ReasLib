/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Limits.Colimit.Concrete
public import ReasLib.CategoryTheory.Limits.Types.Filtered.Representatives
public import ReasLib.CategoryTheory.Sites.Hypercovering.PresheafTarget.Cech.Colimit
import Mathlib.Tactic.CrossRefAttribute

/-!
# Stage representatives in presheaf-target hypercovering Cech cohomology

The Cech cohomology groups of hypercoverings of a fixed presheaf form a filtered diagram after
maps are identified up to simplicial homotopy.  This leaf provides the canonical colimit, its
stage maps, and the representative/common-refinement API for elements of that colimit. The
terminal-target comparison with site cohomology lives in the separate `TerminalComparison` leaf.
-/

@[expose] public section

noncomputable section

universe w v u

namespace CategoryTheory.HypercoveringOf.Cech

open Limits

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}
variable {𝒢 : Cᵒᵖ ⥤ Type (max w v)}

section Representatives

variable [HasWeakSheafify J AddCommGrpCat.{max w v}]

end Representatives

end CategoryTheory.HypercoveringOf.Cech
