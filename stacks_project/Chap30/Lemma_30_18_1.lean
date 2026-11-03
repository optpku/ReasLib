/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Chow
import StacksCheckRecall

open AlgebraicGeometry
open CategoryTheory
open scoped AlgebraicGeometry

universe u

/- Lemma 30.18.1: a separated finite-type morphism `f : X ⟶ S` to a Noetherian scheme admits a
proper surjective morphism `π : X' ⟶ X` and an immersion of `X'` into some relative projective
space over `S`, compatible with `f`; moreover, `π` is an isomorphism over a dense open of `X`.
-/

