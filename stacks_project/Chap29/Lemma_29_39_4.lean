/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.ProjectiveSpace
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

/- Lemma 29.39.4: Let `f : X ⟶ S` be a finite-type morphism of schemes with affine base,
and let `L` be an invertible module on `X`. Then ampleness and relative ampleness of `L`,
relative very ampleness of some or all sufficiently high positive tensor powers, and the
corresponding positive-dimensional relative projective-space presentations are equivalent. -/

