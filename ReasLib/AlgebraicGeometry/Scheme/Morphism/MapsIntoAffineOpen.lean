/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.OpenImmersion

/-!
# Factorization through an affine open

A scheme morphism maps into an affine open when it factors through an open
immersion from an affine scheme into its target.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- A morphism of schemes factors through some affine open immersion into the
target. -/
def MapsIntoAffineOpen {X S : Scheme.{u}} (f : X ⟶ S) : Prop :=
  ∃ (U : Scheme.{u}) (_ : IsAffine U) (i : U ⟶ S) (_ : IsOpenImmersion i) (g : X ⟶ U),
    g ≫ i = f

end AlgebraicGeometry.Scheme.Hom

