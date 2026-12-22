/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.CyclesOnFibers
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberCycleFamily
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.AssociatedCycle
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.Specialization
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberCycleFamily.Operations
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.Principal
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Birational.FunctionFieldDegree
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite
import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite.GenericPoints
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ClassGroup
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.Module.RegularMeromorphicSection
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TopSections
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Pullback.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Sections
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.OrderOfVanishing.MeromorphicSection
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.MeromorphicSection
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.MeromorphicFunction.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Composition
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Sections
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Weak
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Localization
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Dominant.Integral
import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections.Linear
import ReasLib.AlgebraicGeometry.RingedSpace.Module.RegularSection
import ReasLib.RingTheory.Localization.TotalQuotient
public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.IrreducibleComponent
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.UniversalHomeomorphism
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Factorization
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.Spectral.ConstructibleTopology
import ReasLib.AlgebraicGeometry.Scheme.Topology.Valuation
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure.Finiteness
public import ReasLib.AlgebraicGeometry.AlgebraicCycle.Fundamental
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.LocallyPrincipal
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Lattice
public import ReasLib.AlgebraicGeometry.Scheme.Module.ZeroScheme

/-!
# Cycle-level actions of relative cycles

This file records cartesian-square-indexed operations on cycle groups, compatible with
proper pushforward, flat pullback, and trivial-restriction Gysin, together with the
action associated to a relative cycle.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry
open AlgebraicGeometry.Scheme (Modules)
open AlgebraicGeometry.Scheme.Modules hiding pullback
open AlgebraicGeometry.Scheme.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.RelativeCycle

/-- The fibre product of `f : X ⟶ Y` along `g : Y' ⟶ Y`, as a scheme over `S`. -/
noncomputable abbrev pullbackOver
    {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y) {Y' : Over S} (g : Y' ⟶ Y) :
    Over S :=
  Over.mk (pullback.snd f.left g.left ≫ Y'.hom)

/-- The second projection of the fibre product `Y' ×_Y X` as a morphism over `S`. -/
noncomputable def pullbackOverSnd
    {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y) {Y' : Over S} (g : Y' ⟶ Y) :
    pullbackOver f g ⟶ Y' :=
  Over.homMk (pullback.snd f.left g.left)

end AlgebraicGeometry.RelativeCycle
