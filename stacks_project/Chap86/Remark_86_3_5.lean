/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Quasicoherent.Pushforward.SheafyTrace.Finiteness
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules
open AlgebraicGeometry.AlgebraicSpace.DerivedQCoh
open CategoryTheory CategoryTheory.MonoidalClosed

universe u

/- Remark 86.3.5 (1): in the situation of Lemma 86.3.3, if both derived internal Hom
objects have quasi-coherent cohomology, then the sheafy-trace morphism (86.3.2.1)
is an isomorphism. -/

/- Remark 86.3.5 (2): the sheafy-trace morphism is an isomorphism if `L` and
`Rf_* L` are perfect. -/

/- Remark 86.3.5 (3): the sheafy-trace morphism is an isomorphism if `K` is bounded
below and `L` and `Rf_* L` are pseudo-coherent. -/

