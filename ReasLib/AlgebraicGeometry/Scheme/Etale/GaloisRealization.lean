/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Etale.FiniteGaloisEquivalence
public import ReasLib.CategoryTheory.Action.Discrete.Orbits
public import ReasLib.AlgebraicGeometry.Scheme.FieldValuedPoint.Coproduct

/-!
# Tools for realizing Galois actions by étale schemes

This module collects the finite Galois constructions for étale schemes over a field,
the orbit decomposition for discrete continuous actions of compact groups, and
the description of field-valued points of a scheme coproduct in terms of its
summands.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.DiscreteContAction.OrbitDecomposition
open scoped FintypeCatDiscrete

noncomputable section
universe u

namespace AlgebraicGeometry.Scheme.Etale.GaloisRealization

variable (K Ksep : Type u) [Field K] [Field Ksep] [Algebra K Ksep]
  [IsSepClosure K Ksep]

end AlgebraicGeometry.Scheme.Etale.GaloisRealization

end
