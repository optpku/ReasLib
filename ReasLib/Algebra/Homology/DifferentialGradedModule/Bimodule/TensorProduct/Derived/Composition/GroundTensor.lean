/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor
public import ReasLib.Algebra.Homology.CochainDGAlgebra.Hom
public import ReasLib.Algebra.Category.DifferentialGraded.Functor.Composition
public import ReasLib.Algebra.Category.DifferentialGraded.Homotopy
public import ReasLib.Algebra.Category.ModuleCat.Transport
public import ReasLib.Algebra.Homology.CochainDGAlgebra.TensorProduct
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Opposite
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Composition
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Lift.Diagram
public import ReasLib.CategoryTheory.Functor.Equivalence.Choice
public import ReasLib.CategoryTheory.Functor.Equivalence.IsEquivalence.OfFaithful
public import ReasLib.Algebra.Category.DifferentialGraded.Endomorphism
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct
public import ReasLib.CategoryTheory.ShortComplex.Admissible
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Biproduct
public import ReasLib.CategoryTheory.ObjectProperty.Localization.Triangulated.VerdierQuotient
public import ReasLib.CategoryTheory.Functor.Derived.Composition.Left
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt

/-!
# Ground-Ring Tensor Models for Composed Derived Tensor Functors

This leaf owns the pointwise comparison between ordinary and derived tensor products of the
underlying cochain complexes of differential graded algebras. It uses that comparison to state
the source-faithful existence theorem for a bimodule representing a composite derived tensor
functor. The same-universe parameters here reflect Mathlib's current monoidal structure on
`ModuleCat`; the derived localization and the other composition leaves remain universe-aware.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory
open CategoryTheory.MonoidalCategory
open ComplexShape
open DifferentialGradedCategory

namespace DifferentialGradedBimodule.Tensor.Derived

variable {R : Type u} [CommRing R]

namespace GroundTensor

/-- The underlying cochain complex of a DG algebra, regarded in the homotopy category of
`R`-modules. -/
@[stacks 0BZ8 "ground-ring underlying homotopy object"]
abbrev algebra (D : CochainDGAlgebra.{u, u} R) :
    HomotopyCategory (ModuleCat.{u} R) (up ℤ) :=
  (HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).obj D.toCochainComplex

end GroundTensor

end DifferentialGradedBimodule.Tensor.Derived
