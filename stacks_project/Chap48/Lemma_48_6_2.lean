/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.RightAdjoint.BaseChange.Affine
public import stacks_project.Chap36.Lemma_36_4_1
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory DerivedCategory.Plus.CohomologyIn

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

open BaseChange

/- Lemma 48.6.2 (1): for a Tor-independent cartesian square of quasi-compact,
quasi-separated schemes with `Y` and `Y'` affine and `f` proper, flat, and of finite
presentation, the right-adjoint base-change map is an isomorphism on every
`K : DerivedQCoh Y`. -/

/- Lemma 48.6.2 (2): for a Tor-independent cartesian square of quasi-compact,
quasi-separated schemes with `Y` and `Y'` affine, `f` proper and perfect, and `Y`
Noetherian, the right-adjoint base-change map is an isomorphism on every
`K : DerivedQCoh Y`. -/

/- Lemma 48.6.2 (3): for a Tor-independent cartesian square of quasi-compact,
quasi-separated schemes with `Y` and `Y'` affine, `f` proper, `g` of finite Tor
dimension, and `Y` Noetherian, the right-adjoint base-change map is an isomorphism on
every `K : DerivedQCoh.Plus Y`. -/

end AlgebraicGeometry.Scheme.DerivedQCoh
