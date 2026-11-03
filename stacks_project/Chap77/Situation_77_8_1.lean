/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import Mathlib.AlgebraicGeometry.AffineScheme
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.FlatOver.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeRealization

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory

universe u

variable (R : Type u) [CommRing R]
variable (X : AlgebraicSpace (Spec (CommRingCat.of R)))

/- 0CWA::statement_repair::1 — Situation 77.8.1: `S = Spec (CommRingCat.of R)` is an affine scheme, `X` is an
algebraic space over `S`, `u : ℱ ⟶ 𝒢` is a map of quasi-coherent 𝒪_X-modules, and
`𝒢` is flat over `S`. -/

#check (Spec (CommRingCat.of R) : Scheme.{u})
#check (inferInstance : IsAffine (Spec (CommRingCat.of R)))
#check (X : AlgebraicSpace (Spec (CommRingCat.of R)))

