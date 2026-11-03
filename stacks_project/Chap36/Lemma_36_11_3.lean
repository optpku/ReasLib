/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Pushforward.Coherent

@[expose] public section

open CategoryTheory
open DerivedCategory.TStructure

noncomputable section

universe u

/- Lemma 36.11.3: derived pushforward along a locally finite type morphism to a
Noetherian scheme preserves bounded coherent cohomology when every cohomology sheaf
has proper support over the base. -/

