/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.InducedCategory
public import ReasLib.AlgebraicGeometry.FormalSpectrum.FiniteTypeInverseSystem
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.FiniteTypeOver
public import ReasLib.AlgebraicGeometry.FormalSpectrum.Colimit

/-!
# Colimit of Spec of a finite-type inverse system

An object `(B_I)` of `FiniteTypeInverseSystem A` determines the affine formal
algebraic space `Y = colim Spec(B_I)` over `Spf(A)`, together with the
contravariant comparison functor to the finite-type slice.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.AffineFormalAlgebraicSpace
open AlgebraicGeometry.FormalAlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AffineFormalAlgebraicSpace

variable {S : Scheme.{u}} {A : Type u} [CommRing A] [TopologicalSpace A]
  [TopologicalRing.IsWeaklyAdmissibleRing A] (hA : Spec (.of A) ⟶ S)
  [HasWeakSheafify (Scheme.fppfTopology.over S) (Type u)]

end AlgebraicGeometry.AffineFormalAlgebraicSpace
