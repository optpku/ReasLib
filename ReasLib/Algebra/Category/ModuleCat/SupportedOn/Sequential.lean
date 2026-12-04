/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.InverseSystem.Sequential
public import ReasLib.Algebra.Category.ModuleCat.SupportedOn.Derived
public import ReasLib.Algebra.Category.ModuleCat.SupportedOn.NonminimalPrimeSequence
public import ReasLib.Algebra.Category.ModuleCat.SupportedOn.PointTerms
public import ReasLib.RingTheory.KrullDimension.Finite
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Topology.KrullDimension

/-!
# Localizing transition maps of sequential inverse systems

For a sequential inverse system of `A`-modules and indices `m ≤ k`,
`localizedModuleTransitionMap` localizes the transition map from stage `k`
to stage `m` at a prime `p`. The result is a morphism of modules over the
local ring `Aₚ`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Set TopologicalSpace

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.SupportedOn

variable {A : Type u} [CommRing A]

/-- The localized module map induced by a transition map of an inverse system. -/
noncomputable def localizedModuleTransitionMap
    (F : SequentialInverseSystem (ModuleCat.{u} A)) {m k : ℕ} (hmk : m ≤ k)
    (p : PrimeSpectrum A) :
    ModuleCat.of (Localization.AtPrime p.asIdeal)
        (LocalizedModule.AtPrime p.asIdeal (F.obj (op k))) ⟶
      ModuleCat.of (Localization.AtPrime p.asIdeal)
        (LocalizedModule.AtPrime p.asIdeal (F.obj (op m))) :=
  ModuleCat.ofHom
    (LocalizedModule.map p.asIdeal.primeCompl (F.transitionMap hmk).hom)

end CategoryTheory.ModuleCat.SupportedOn
