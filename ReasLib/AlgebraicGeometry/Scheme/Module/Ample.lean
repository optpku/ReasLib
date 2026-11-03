/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.NonvanishingOpen
public import ReasLib.AlgebraicGeometry.Scheme.Module.Monoidal
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Ample Invertible Module Sheaves on Schemes

This file owns the scheme-level definition of ampleness. Ampleness adds quasi-compactness and
affine-neighborhood requirements to the nonvanishing-open theory of invertible modules.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open Opposite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- An affine open neighborhood of a point of a scheme. -/
@[stacks 01PS "affine open neighborhood"]
def AffineOpenNeighborhood (x : X) (U : X.Opens) : Prop :=
  x ∈ (U : Set X) ∧ IsAffineOpen U

end AlgebraicGeometry.Scheme.Modules
