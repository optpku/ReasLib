/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.QuasiAffine.OpenImmersion
import StacksCheckRecall

open CategoryTheory

universe u

/- Lemma 28.18.5: if `j : U ⟶ V` is an open immersion of quasi-affine schemes, then the square
formed by `j`, the canonical maps `U.toSpecΓ` and `V.toSpecΓ`, and
`AlgebraicGeometry.Spec.map j.appTop` is cartesian. -/

