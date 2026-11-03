/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.CategoryTheory.Sites.Types.FullSubsite
import StacksCheckRecall

open CategoryTheory CategoryTheory.Limits Opposite

universe u

/- 7.15.3.1: if a full site of sets has a singleton e, then its sheaves are
   equivalent to sets, with i⁻¹ ℱ = ℱ(e) and i_* E = (U ↦ Mor_Sets(U, E)). -/

