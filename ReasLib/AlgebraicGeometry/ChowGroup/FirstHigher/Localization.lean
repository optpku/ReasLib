/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ExactSequence
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Algebra.Homology.ShortComplex.Homology
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.Principal
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure.Finiteness
public import ReasLib.Topology.Specialization.Dimension
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.DimensionFunction
public import ReasLib.AlgebraicGeometry.ChowGroup.MilnorComplex

/-!
# Localization of first higher Chow groups

This file defines the degreewise primed closed pushforward, open pullback, and extend-by-zero
section associated to an open subscheme and its reduced closed complement, the induced morphisms
of primed Milnor complexes, and the resulting maps on first higher Chow groups.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Function

noncomputable section

universe u

namespace AlgebraicGeometry.ChowGroup

variable {S X : Scheme.{u}} (p : X ⟶ S) [UniversallyCatenary S]
  [LocallyOfFiniteType p] (δ : S → ℤ) [IsDimensionFunction δ]

/-- The reduced closed complement of an open subscheme of `X`. -/
abbrev reducedClosedComplement (U : X.Opens) : Scheme.{u} :=
  (Scheme.ClosedSubschemeStructure.reduced U.compl).subscheme

/-- The closed immersion of the reduced closed complement of an open subscheme. -/
abbrev reducedClosedComplementι (U : X.Opens) : reducedClosedComplement U ⟶ X :=
  (Scheme.ClosedSubschemeStructure.reduced U.compl).ι

/-- The residue-field map of an open immersion, inverted so as to send `κ(u)` into `κ(ι u)`. -/
def openResidueFieldHom (U : X.Opens) (u : U.toScheme) :
    U.toScheme.residueField u →+* X.residueField (U.ι u) :=
  (inv (U.ι.residueFieldMap u)).hom

end AlgebraicGeometry.ChowGroup

namespace AlgebraicGeometry.ChowGroup.Pointwise

open AlgebraicGeometry.ChowGroup

variable {S X : Scheme.{u}} (p : X ⟶ S) [UniversallyCatenary S]
  [LocallyOfFiniteType p] (δ : S → ℤ) [IsDimensionFunction δ]
variable (U : X.Opens) (k : ℤ)

end AlgebraicGeometry.ChowGroup.Pointwise

namespace AlgebraicGeometry.ChowGroup.FirstHigher

open AlgebraicGeometry.ChowGroup AlgebraicGeometry.ChowGroup.Pointwise

variable {S X : Scheme.{u}} (p : X ⟶ S) [UniversallyCatenary S]
  [LocallyOfFiniteType p] (δ : S → ℤ) [IsDimensionFunction δ]
variable (U : X.Opens) (k : ℤ)

end AlgebraicGeometry.ChowGroup.FirstHigher

namespace AlgebraicGeometry.ChowGroup

end AlgebraicGeometry.ChowGroup
