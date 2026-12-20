/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.Composition
import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Affine
import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat.Over.Composition
public import ReasLib.AlgebraicGeometry.BivariantClass.ProperPushforward
public import ReasLib.AlgebraicGeometry.ChowGroup.ProjectiveBundle.FormulaMap
public import ReasLib.AlgebraicGeometry.Scheme.ProjectiveLineFamily
public import ReasLib.AlgebraicGeometry.BivariantClass.OpenRestriction.Completion
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Conditions
public import ReasLib.AlgebraicGeometry.Scheme.Module.Biproduct
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.IrreducibleComponent
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.UniversalHomeomorphism
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.Spectral.ConstructibleTopology
import ReasLib.AlgebraicGeometry.Scheme.Topology.Valuation
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.Stalk
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.MeromorphicFunction.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Composition
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Sections
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Localization
public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Dominant.Integral
public import ReasLib.AlgebraicGeometry.Scheme.Module.Support
public import ReasLib.AlgebraicGeometry.Scheme.Topology.MinimalSpecialization
import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections.Linear
import ReasLib.AlgebraicGeometry.RingedSpace.Module.RegularSection
import ReasLib.RingTheory.Ideal.AssociatedPrime.Weak.ZeroDivisor
import ReasLib.RingTheory.Localization.TotalQuotient
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Birational.FunctionFieldDegree
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite.GenericPoints
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.PullbackStalk
public import ReasLib.RingTheory.LocalRing.TameSymbol.Determinant
import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.MeromorphicSection.Denominator
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Graph
public import ReasLib.AlgebraicGeometry.Correspondence.Chow
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# From the relative self-product to the product over a field

For a morphism `p : P ⟶ X` of schemes over a field `k`,
`relativeProductMap p` sends the fiber product `P ×_X P` to the product
`P ×_k P` by pairing the two pullback projections. This map places the
relative diagonal of a projective bundle in the product over the ground
field, the ambient space for Chow correspondences.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Correspondence
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry BigOperators MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.ChowGroup.ProjectiveBundle

variable {k : Type u} [Field k]

/-- The canonical map from the relative self-product of `P` over `X` to the product
of `P` with itself over the ground field. -/
def relativeProductMap {X P : SchemeOverField k} (p : P ⟶ X) :
    pullback p p ⟶ P ⨯ P :=
  prod.lift (pullback.fst p p) (pullback.snd p p)

end AlgebraicGeometry.ChowGroup.ProjectiveBundle
