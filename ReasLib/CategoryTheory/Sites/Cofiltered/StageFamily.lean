/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Cofiltered.Basic

/-!
# Compatible sheaf families on cofiltered site diagrams

This file owns the stage-level category of compatible sheaf families.  It deliberately
does not use the colimit category or its topology; colimit-site constructions belong to
the chapter-level bridge API built on this module.
-/

@[expose] public section

noncomputable section

open Opposite

universe uI uC vC w

namespace CategoryTheory

namespace CofilteredSiteDiagram

namespace StageSheafPullback

end StageSheafPullback

namespace StageFamily

end StageFamily

end CofilteredSiteDiagram

end CategoryTheory
