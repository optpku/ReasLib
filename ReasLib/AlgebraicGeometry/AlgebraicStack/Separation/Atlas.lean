/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Separation.Object
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Flat
public import ReasLib.AlgebraicGeometry.GroupoidsOver.LocallyOfFinitePresentation

/-!
# Separation and morphism properties for algebraic stack atlases

This module re-exports the separation API for algebraic stacks, including the
Deligne–Mumford, quasi-Deligne–Mumford, separated, and quasi-separated conditions.
It also re-exports flatness and local finite presentation for representable
morphisms of categories fibred in groupoids.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace IsDM

end IsDM

namespace IsQuasiDM

end IsQuasiDM

end AlgebraicGeometry.AlgebraicStack
