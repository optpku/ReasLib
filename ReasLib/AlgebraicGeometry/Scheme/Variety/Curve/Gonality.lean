/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Order.Lattice.Nat
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Line.Curve
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Birational.FunctionFieldDegree
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve.Model

/-!
# Gonality of a projective curve

The gonality of a projective curve `X` over `k` is the smallest degree of a
nonconstant morphism `X ⟶ ℙ¹_k`, realized as the infimum of function-field
degrees of dominant finite morphisms over `k` to `ProjectiveSpace.schemeOver k 1`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Curve

end AlgebraicGeometry.Curve

namespace AlgebraicGeometry.NonsingularProjectiveModel.WithIso

end AlgebraicGeometry.NonsingularProjectiveModel.WithIso
