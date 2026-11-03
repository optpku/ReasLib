/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.ClosedImmersion.InternalHom
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u

/- Lemma 48.9.3: for a closed immersion `i : Z ⟶ X` of schemes and every
`K : D(O_X)`, derived pushforward of the canonical `RHom(O_Z, K)` is isomorphic
to the canonical ambient `RHom(i_*O_Z, K)` in `D(O_X)`. -/

