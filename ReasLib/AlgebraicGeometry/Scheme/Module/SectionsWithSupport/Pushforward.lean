/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.SectionsWithSupport

/-!
# Pushforward of sections with support

This file records compatibility between pushforward of module sheaves and sections supported in a
closed subset.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

open SheafOfModules.ClosedSubset.SectionsWithSupport

end AlgebraicGeometry.Scheme.Modules
