/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.NumericalType

/-!
# Relabeling and equivalence of numerical types

A relabeling is a bijection of the finite index sets that preserves
multiplicities, weights, and component genera, as well as the intersection
matrix under simultaneous relabeling of rows and columns.
`NumericalType.Equivalent` asserts that such a relabeling exists.
-/

namespace NumericalType

/-- The componentwise preservation conditions for a relabeling of numerical types. -/
public structure IsRelabeling (T T' : NumericalType) (e : Fin T.n ≃ Fin T'.n) : Prop where
  /-- Relabeling preserves multiplicities. -/
  multiplicity_eq : ∀ i, T.multiplicity i = T'.multiplicity (e i)
  /-- Relabeling preserves intersection-matrix entries. -/
  intersection_eq : ∀ i j, T.intersection i j = T'.intersection (e i) (e j)
  /-- Relabeling preserves weights. -/
  weight_eq : ∀ i, T.weight i = T'.weight (e i)
  /-- Relabeling preserves component genera. -/
  componentGenus_eq : ∀ i, T.componentGenus i = T'.componentGenus (e i)

/-- Construct a data-preserving relabeling from its four componentwise equalities. -/
public def IsRelabeling.of {T T' : NumericalType} {e : Fin T.n ≃ Fin T'.n}
    (multiplicity_eq : ∀ i, T.multiplicity i = T'.multiplicity (e i))
    (intersection_eq : ∀ i j,
      T.intersection i j = T'.intersection (e i) (e j))
    (weight_eq : ∀ i, T.weight i = T'.weight (e i))
    (componentGenus_eq : ∀ i,
      T.componentGenus i = T'.componentGenus (e i)) :
    IsRelabeling T T' e :=
  { multiplicity_eq, intersection_eq, weight_eq, componentGenus_eq }

namespace IsRelabeling

end IsRelabeling

/-- Two numerical types are equivalent when some relabeling preserves all their data. -/
public def Equivalent (T T' : NumericalType) : Prop :=
  ∃ e : Fin T.n ≃ Fin T'.n, IsRelabeling T T' e

end NumericalType
