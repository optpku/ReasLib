/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Perfect.Pushforward.InternalHom

/-! # Perfect derived pushforward of sheaf Hom -/

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory TopologicalSpace
open AlgebraicGeometry.AlgebraicSpace.ModuleDerived

universe u

/- Lemma 75.22.3: Derived sheaf Hom from a perfect object into a bounded coherent
relatively flat complex with proper support has perfect derived pushforward. -/

