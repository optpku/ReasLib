/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.LocalRing.ResidueField.Instances
public import Mathlib.RingTheory.RingHom.PurelyInseparable
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Locality of tensor products

This leaf owns the local-algebra criterion for a tensor product in which one
factor is integral and one of the two canonical maps of residue fields is
purely inseparable.  The localness and integrality witnesses are ordinary
arguments, so a consumer can use the API without installing noncanonical
temporary instances.  The residue condition is attached directly to
`IsLocalRing.ResidueField.map`, rather than to an arbitrarily chosen algebra
structure on residue fields.

@stack 092Y
-/

@[expose] public section

open scoped TensorProduct

universe u v w

namespace Algebra.TensorProduct.Locality

variable {A : Type u} {B : Type v} {C : Type w}
variable [CommRing A] [CommRing B] [CommRing C]
variable [Algebra A B] [Algebra A C]
variable [IsLocalRing A] [IsLocalRing B] [IsLocalRing C]

/-- The residue-field hypothesis used by the tensor-product locality
criterion: at least one of the two canonical residue-field maps is purely
inseparable.  The localness proofs are explicit inputs, so this predicate does
not depend on temporary residue-field instances. -/
@[stacks 092Y "purely inseparable tensor-product residue condition"]
def residueFieldPurelyInseparable
    (hAB : IsLocalHom (algebraMap A B))
    (hAC : IsLocalHom (algebraMap A C)) : Prop :=
  (@IsLocalRing.ResidueField.map A C _ _ _ _ (algebraMap A C) hAC).IsPurelyInseparable ∨
    (@IsLocalRing.ResidueField.map A B _ _ _ _ (algebraMap A B) hAB).IsPurelyInseparable

end Algebra.TensorProduct.Locality

namespace Algebra.TensorProduct.Locality

variable {A : Type u} {B : Type v} {C : Type w}
variable [Field A] [CommRing B] [Field C]
variable [Algebra A B] [Algebra A C] [IsLocalRing B]

end Algebra.TensorProduct.Locality
