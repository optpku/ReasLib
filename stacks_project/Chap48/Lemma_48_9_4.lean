/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.ClosedImmersion.InternalHom
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open scoped CartesianClosed

noncomputable section

universe u

/- Lemma 48.9.4: for a closed-subspace morphism `i : Z ⟶ X`, derived internal Hom from
`R(i)_* M` to `K` is isomorphic to the derived pushforward of the internal Hom from `M` to the
canonical derived Hom from the structure sheaf. -/

