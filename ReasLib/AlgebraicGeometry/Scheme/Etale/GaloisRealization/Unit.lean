/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Etale.GaloisRealization
public import ReasLib.AlgebraicGeometry.Scheme.Etale.OverField.Components

/-!
# Imports for the unit of étale Galois realization

This module re-exports the setup for Galois realization of étale schemes over a field.
The imported material includes the finite étale Galois equivalence, orbit decompositions
of discrete continuous actions, and field-valued points of coproducts. It also provides
the canonical map from the coproduct of residue-field spectra to an étale scheme over
a field.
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
variable (Y : (Spec (.of K)).Etale)

end AlgebraicGeometry.Scheme.Etale.GaloisRealization

end
