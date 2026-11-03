/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.CochainComplexPlus
public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Constructor
public import ReasLib.CategoryTheory.Filtration.Complex.Convergence
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cech.Presheaf
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cech.Sections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections.Bounded
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections.Pushforward.Bounded
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Sections

/-! @stack 08BN -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open DerivedCategory.TStructure
open ComplexShape HomologicalComplex₂

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{u}} {ι : Type u}

/- Domain-style sampling for Lemma 20.25.1:
- primary domain: Čech-to-derived-global-sections comparison for bounded-below complexes of
  `𝒪_X`-modules on a ringed space, with the natural target owner level
  `ModuleCat (globalSectionsRing X)`;
- sampled owner declarations:
  `RingedSpace.hasFiniteProducts_over`,
  `moduleGlobalSectionsFunctor`,
  `ModuleCech.Presheaf.complex`,
  `ModuleCech.Presheaf.cohomology`,
  `sectionsRingOnOpen`,
  `moduleSectionsEvaluation_additive`,
  `ObjectProperty.lift`,
  `FilteredComplex`,
  `IsAssociatedToFilteredComplex`,
  `DerivedCategory.Plus.Q`,
  `Functor.RightDerived.Bounded.functor`;
- best owner abstraction: the bounded-below comparison should be centered on the
  `Γ(X, 𝒪_X)`-module-valued owners `moduleGlobalSectionsFunctor`,
  `ModuleCech.Presheaf.complex (⊤ : Opens X.carrier)`, and
  `Module.Derived.GlobalSections.Bounded.functor X`; the source-facing comparison should target
  the canonical composite from bounded-below complexes into that owner, with forgetting to
  `AddCommGrpCat` treated only as a bridge/view;
- primitive data: the ringed space `X`, the indexed family of opens `𝒰`, and a bounded-below
  complex `K : CochainComplex.Plus (RingedSpace.Modules X)`;
- derived API: the bounded-below total Čech functor, the bounded-below derived global-sections
  functor, the comparison natural transformation, and the resulting spectral-sequence existence
  theorem.

Source/core/bridge triage:
- `source-facing`: existence of a Čech-to-derived-global-sections comparison with the injective-
  case isomorphism property, and the spectral-sequence existence theorem
  `exists_moduleCechToDerivedGlobalSectionsSpectralSequence`;
- `core/canonical`: `moduleGlobalSectionsFunctor`, `ModuleCech.Presheaf.complex`,
  `ModuleCech.Presheaf.cohomology`, `sectionsRingOnOpen`, `ObjectProperty.lift`,
  `FilteredComplex`,
  `IsAssociatedToFilteredComplex`, `DerivedCategory.Plus.Q`,
  `Functor.RightDerived.Bounded.functor`, and `FilteredComplex.convergesToCohomology`;
- `bridge/view`: forgetting the resulting `Γ(X, 𝒪_X)`-module-valued constructions to
  `AddCommGrpCat`.

This file keeps only the local bounded-below comparison layer; the public owners now stay at the
canonical `Γ(X, 𝒪_X)`-module level, with additive forgetting left to existing bridge
functors. -/

-- Proof sketch: the Čech direction is supported in nonnegative degrees, and the input complex is
-- bounded below, so only finitely many summands contribute to sufficiently negative total degrees.
-- Hence the total complex remains bounded below.

section DerivedComparison

variable (X)

local notation "ΓModX" => ModuleCat (globalSectionsRing X)
local notation "KplusMod" => CochainComplex.Plus (RingedSpace.Modules X)
local notation "DplusΓX" => DerivedCategory.Plus ΓModX
local notation "HΓX" => DerivedCategory.Plus.homologyFunctor ΓModX
local notation "KplusToDplusModX" =>
  (DerivedCategory.Plus.Q : KplusMod ⥤ DerivedCategory.Plus (RingedSpace.Modules X))
local notation "RΓplus" => Module.Derived.GlobalSections.Bounded.functor X

-- Proof sketch: choose a bounded-below injective resolution of the input complex, form the
-- rowwise Čech double complex on that injective resolution, and compare both the total Čech
-- complex and the derived global-sections complex with the total complex of the double complex.
-- Injective sheaf modules are Čech-acyclic on an open cover, so the resulting comparison is a
-- quasi-isomorphism and is natural in the input complex.

-- Proof sketch: choose a Cartan-Eilenberg resolution of the bounded-below complex `K`, apply the
-- Čech construction rowwise to obtain a triple complex, reinterpret it as a double complex, and
-- then take the second spectral sequence. The `E₂`-page identifies with Čech cohomology of the
-- cohomology sheaves, and convergence follows from the boundedness of the Cartan-Eilenberg model.

end DerivedComparison

end AlgebraicGeometry.RingedSpace
