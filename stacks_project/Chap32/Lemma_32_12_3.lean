/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Chow.FiniteComponents

open AlgebraicGeometry
open CategoryTheory

universe u

/- Lemma 32.12.3: let `S` be quasi-compact and quasi-separated, and let `f : X ⟶ S` be a
separated morphism of finite type. If `X` has finitely many irreducible components, then there is
a Chow modification of `f` whose proper surjective morphism is an isomorphism over a dense open
of `X`. -/

