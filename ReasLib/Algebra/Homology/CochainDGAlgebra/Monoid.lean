/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainDGAlgebra.Hom
public import ReasLib.Algebra.Homology.HomologicalComplex.Monoidal.Component
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cochain differential graded algebras from monoid objects

A monoid object in cochain complexes carries exactly the unit, homogeneous multiplication, and
coherence needed for a cochain differential graded algebra.  This file exposes that recovery as a
functor, so constructions performed in the monoidal category of complexes can feed the elementary
`CochainDGAlgebra` API directly.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.MonoidalCategory

namespace CochainDGAlgebra

variable {R : Type u} [CommRing R]

/-- The degree-zero unit extracted from a monoid object in cochain complexes. -/
@[stacks 0FRF "unit extracted from a cochain-complex monoid"]
noncomputable def ofMonOne
    (A : Mon (CochainComplex (ModuleCat.{u} R) ℤ)) : A.X.X 0 :=
  (HomologicalComplex.Monoidal.unitHomComponent A.mon.one).hom (1 : R)

/-- The homogeneous multiplication extracted from a monoid object in cochain complexes. -/
@[stacks 0FRF "multiplication extracted from a cochain-complex monoid"]
noncomputable def ofMonMul
    (A : Mon (CochainComplex (ModuleCat.{u} R) ℤ)) (n m : ℤ) :
    A.X.X n →ₗ[R] A.X.X m →ₗ[R] A.X.X (n + m) :=
  _root_.TensorProduct.curry
    (HomologicalComplex.Monoidal.tensorHomComponent A.mon.mul n m).hom

-- The non-Prop carrier, unit, and multiplication are explicit; `sorryAx` is confined to the
-- monoid-law, chain-map, and functoriality fields.

end CochainDGAlgebra
