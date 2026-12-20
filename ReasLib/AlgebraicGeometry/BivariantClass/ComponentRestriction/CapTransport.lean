/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.ComponentRestriction
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteLocallyFree.Operations
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-!
# Transport across equal gradings for component restrictions

For an integer-graded family of additive commutative groups, an equality of
degrees induces an additive equivalence between the corresponding groups.
This module shows that the transported element is heterogeneously equal to
the original element. It also re-exports the open subscheme and base-change
constructions for component restrictions and the flat pullback modules for
Chow groups.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass.ComponentRestriction

private theorem grading_cast_heq {M : ℤ → Type*} [∀ n, AddCommGroup (M n)]
    {a b : ℤ} (h : a = b) (x : M a) : HEq (AddEquiv.cast h x) x := by
  subst b
  rfl

end AlgebraicGeometry.BivariantClass.ComponentRestriction
