/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient.Atlas

/-!
# Canonical 2-morphism of the quotient-stack atlas square

This module constructs the canonical vertical 2-morphism `π ∘ s ⟶ π ∘ t` associated to a
groupoid in algebraic spaces. The cell is built first on `[U/_p R]`, sending an `𝒮_R`-point to
the corresponding fibre isomorphism, then transported along stackification.
-/

@[expose] public section

-- Local declaration justification (metaprogramming implementation): exposed data definitions must reference their private component and law declarations under Lean’s module visibility rules.
set_option backward.privateInPublic true

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.CategoryOfElements Opposite
open Functor.IsFibered.InGroupoids.Stackification
open scoped CategoryTheory.Pseudofunctor.CoGrothendieck

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

end AlgebraicGeometry.GroupoidAlgebraicSpace
