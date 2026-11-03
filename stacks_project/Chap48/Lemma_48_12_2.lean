/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.RightAdjoint.OpenRestriction
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

/- Lemma 48.12.2 (1): if `f : X ⟶ Y` is proper, flat, and of finite presentation over
a quasi-compact and quasi-separated scheme, then a right adjoint `a` to `pushforward f`
sends objects supported on a closed subset `T` to objects supported on its inverse image. -/

/- Lemma 48.12.2 (2): for every quasi-compact open `V ⊆ Y` and `K : DerivedQCoh Y`,
the open-restriction comparison (48.4.1.1) for a right adjoint `a` to `pushforward f`
is an isomorphism when `f` is proper, flat, and of finite presentation. -/

end AlgebraicGeometry.Scheme.DerivedQCoh
