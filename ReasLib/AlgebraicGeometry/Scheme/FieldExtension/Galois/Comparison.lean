/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Galois.Notation
public import Mathlib.FieldTheory.IsSepClosed
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Galois.Basic
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.IrreducibleComponents

/-!
# Comparisons between separable-closure base changes

This leaf owns the comparison maps attached to a chosen embedding of separable closures.
The constructions are stated for a morphism to `Spec k`, rather than for an `Over` wrapper,
so they can be reused by connected components, irreducible components, and later descent APIs.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CommRingCat
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

namespace FieldExtension.Galois.SepClosure

/-- The restriction homomorphism `Gal(ksep' / k') → Gal(ksep / k)` attached to an embedding. -/
noncomputable abbrev restrict
    (k k' ksep ksep' : Type u) [Field k] [Field k'] [Field ksep] [Field ksep']
    [Algebra k k'] [Algebra k ksep] [Algebra k' ksep'] [IsSepClosure k ksep]
    [IsSepClosure k' ksep'] [Algebra k ksep'] [IsScalarTower k k' ksep']
    (i : ksep →ₐ[k] ksep') : Gal(ksep'/k') →* Gal(ksep/k) :=
  -- Local instance justification (noncanonical choice): induced by the chosen embedding `i`.
  letI : Algebra ksep ksep' := i.toRingHom.toAlgebra
  IntermediateField.restrictRestrictAlgEquivMapHom k ksep k' ksep'

/-- The `Spec ksep'` automorphism induced by a `k'`-Galois element, viewed over `Spec k`. -/
noncomputable abbrev baseAut
    (k k' ksep' : Type u) [Field k] [Field k'] [Field ksep']
    [Algebra k k'] [Algebra k' ksep'] [Algebra k ksep']
    [IsScalarTower k k' ksep'] (σ : Gal(ksep'/k')) :
    Spec (of ksep') ⟶ Spec (of ksep') :=
  Spec.map (ofHom ((σ.restrictScalars k).symm : ksep' →+* ksep'))

end FieldExtension.Galois.SepClosure

end AlgebraicGeometry
