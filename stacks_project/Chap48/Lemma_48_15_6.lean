/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.ClosedImmersion.NormalExterior

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

/- Lemma 48.15.6: for a Koszul-regular closed immersion into a quasi-compact,
quasi-separated scheme, a chosen right adjoint to derived pushforward sends the structure
sheaf to the exterior power of the normal sheaf shifted by its negative locally constant
rank. -/

/- Under a constant-rank hypothesis, the right-adjoint image of the structure sheaf is globally
isomorphic to the corresponding fixed-rank normal exterior shift. -/

