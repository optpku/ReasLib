/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Graded.Hilbert
public import ReasLib.Algebra.Category.ModuleCat.GrothendieckGroup.Rank.Domain

/-!
# Hilbert functions and generic rank

This leaf identifies the generic-rank Hilbert function of a locally finite graded module over a
field with the dimension of each graded piece.
-/

@[expose] public section

universe u v

namespace GradedModule

open CategoryTheory.ModuleCat Module.EulerPoincareFunction

end GradedModule
