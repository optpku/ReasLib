/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.DirectedAffine.Nonempty
import StacksCheckRecall

/-!
# Nonemptiness of directed affine inverse limits of algebraic spaces

A directed inverse limit of nonempty quasi-compact algebraic spaces with affine
transitions is nonempty.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace
open CategoryTheory.Limits (Cone IsLimit)

universe u

/- Lemma 70.5.3: Let `S` be a scheme. Let `X = lim_i X_i` be the limit of a directed
inverse system of algebraic spaces over `S` with affine transition morphisms
(Lemma 70.4.1). If each `X_i` is quasi-compact and nonempty, then `|X|` is nonempty,
as `Nonempty (Points c.pt)`. -/

