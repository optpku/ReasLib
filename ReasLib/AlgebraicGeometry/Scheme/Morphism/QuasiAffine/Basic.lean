/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.QuasiAffine

/-!
# Quasi-Affine Scheme Morphisms

This leaf owns the affine-target-local formulation of quasi-affine scheme
morphisms and its immediate separatedness and quasi-compactness consequences.
-/

@[expose] public section

open AlgebraicGeometry

universe u

namespace AlgebraicGeometry

/-- A scheme morphism is quasi-affine when the inverse image of every affine
open of its target is a quasi-affine scheme. -/
abbrev QuasiAffineHom {X S : Scheme.{u}} (f : X ⟶ S) : Prop :=
  targetAffineLocally
    (fun {Y T : Scheme} (_ : Y ⟶ T) ↦ Y.IsQuasiAffine) f

end AlgebraicGeometry
