/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import ReasLib.AlgebraicGeometry.GroupoidScheme
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteLocallyFree.Basic
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.Invariant
public import ReasLib.AlgebraicGeometry.GroupoidScheme.QuotientSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType.Point
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.QuotientSheaf.Representability

/-!
# Finite locally free groupoid quotients

If the source and target of a groupoid scheme are finite locally free, the defining
map `(t, s)` is an equivalence relation, and every nonempty closed subset of the object
scheme meets an orbit contained in an affine open, then the fppf quotient is a scheme.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidScheme

/-- The orbit of a point is the image under the target map of the source fibre over it. -/
def orbit {S : Scheme.{u}} (G : GroupoidScheme S) (u : G.U.left) : Set G.U.left :=
  G.t.left '' (G.s.left ⁻¹' {u})

/-- The Fact packaging of the condition that every nonempty closed subset contains a point whose orbit is contained in an affine open. -/
abbrev HasAffineOrbitClosedPoint {S : Scheme.{u}} (G : GroupoidScheme S) : Prop :=
  Fact (∀ (Z : Set G.U.left), IsClosed Z → Z.Nonempty →
    ∃ u ∈ Z, ∃ W : G.U.left.affineOpens, G.orbit u ⊆ (W : Set G.U.left))

end AlgebraicGeometry.GroupoidScheme
