/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Pushforward.Perfect.Tensor

@[expose] public section

open AlgebraicGeometry CategoryTheory
open CategoryTheory.DerivedCategory

noncomputable section

universe u

/- Lemma 36.27.2: for a locally finite type morphism `f : X ⟶ S` to a Noetherian
scheme, the derived pushforward of the derived tensor of a perfect object with a bounded,
termwise coherent and relatively flat complex having cohomologically proper support over
`S` is perfect. -/

