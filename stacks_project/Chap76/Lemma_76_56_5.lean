/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ResolutionProperty.Limit
import StacksCheckRecall

/-!
# Resolution property of directed affine limits of algebraic spaces

A specified inverse limit of quasi-compact, absolutely quasi-separated algebraic
spaces over a scheme with affine transition morphisms has the resolution property
if and only if some stage does.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry AlgebraicSpace

universe u

/- Lemma 76.56.5: a specified inverse limit of quasi-compact and quasi-separated
algebraic spaces over a scheme `S` with affine transition morphisms has the
resolution property if and only if some stage does. -/

