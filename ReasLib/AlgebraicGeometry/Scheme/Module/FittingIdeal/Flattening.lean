/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Complex.Perfect
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.KFlatResolution
public import ReasLib.Algebra.Homology.DerivedCategory.Monoidal.KFlat
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.IntMonoidal
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Subset.Left
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Closed
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Site
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Closure
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import ReasLib.CategoryTheory.ObjectProperty.Representatives
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.LocallyPrincipal
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
public import ReasLib.AlgebraicGeometry.Scheme.Module.FittingIdeal
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject
public import ReasLib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.Support
public import ReasLib.AlgebraicGeometry.Scheme.Module.FittingIdeal.Locus
public import ReasLib.AlgebraicGeometry.Scheme.StrictTransform
import Mathlib.Algebra.Module.Torsion.PrimaryComponent
import ReasLib.AlgebraicGeometry.PrimeSpectrum.Notation
import ReasLib.RingTheory.Flatness.LocallyFree.Finite
import ReasLib.RingTheory.Ideal.Principal
import ReasLib.RingTheory.ReesAlgebra.BlowupChart.Localization

/-!
# Flattening by a Fitting-ideal blowup

Blowing up the Fitting ideal of a finitely presented module sheaf that has constant rank on a
scheme-theoretically dense open produces a locally free strict transform. The canonical kernel
of the pullback-to-strict-transform quotient records the remaining finite-presentation,
vanishing, perfectness, and Tor-dimension properties.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.fittingIdealSheaf.Flattening

/-- The kernel of the canonical quotient from the pullback of a module sheaf to its strict
transform under the blowup of a Fitting ideal. -/
noncomputable abbrev strictTransformKernel
    {X X' : Scheme.{u}} (b : X' ⟶ X) (ℱ : X.Modules) (r : ℕ) :
    (strictTransformAmbient b (𝟙 X)).Modules :=
  kernel (strictTransformπ b ((Scheme.fittingIdealSheaf ℱ r).comap b) (𝟙 X) ℱ)

end AlgebraicGeometry.Scheme.fittingIdealSheaf.Flattening
