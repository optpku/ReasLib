/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Localization
public import ReasLib.CategoryTheory.Adjunction.Restriction.InverseImage
public import ReasLib.CategoryTheory.DerivedCategory.ModulesOnCategory.QuasiCoherent.ChaoticClosure
import Mathlib.Tactic.CrossRefAttribute

/-!
# Quasi-coherent derived modules under a change from the chaotic topology

This leaf specializes inverse-image restriction of an adjunction to the canonical
quasi-coherence property on a chaotic ringed site.  The complex-level K-flat hypothesis in
Lemma 21.43.12 enters through the unit-isomorphism condition that it establishes.
-/

@[expose] public section

-- Keep these operations on the already specified canonical derived-category model.
-- Local instance justification (defeq pin): the ringed-site and commutative-ring-sheaf presentations below denote the same standard quotient; enable both existing reducible presentation owners so their Q objects share that model.

noncomputable section

-- Local instance justification (defeq pin): the generic ringed-site ModuleCat derived owner is
-- required by the derived-category APIs in this presentation.

open CategoryTheory

universe u v w uD vD

namespace CategoryTheory.ModulesOnCategory.Chaotic.TopologyChange

variable {C : Type u} [Category.{v} C]
variable (O : Sheaf (⊥ : GrothendieckTopology C)
  CommRingCat.{max (max u v) w})
variable [((⊥ : GrothendieckTopology C)).HasSheafCompose
  (forget₂ CommRingCat.{max (max u v) w} RingCat.{max (max u v) w})]

variable {D : Type uD} [Category.{vD} D]
variable {epsilonPullback : DerivedCategory
    (SheafOfModules.RingedSite.ringedSiteModuleCategory.{
      u, v, max (max u v) w, max (max u v) w}
      (⊥ : GrothendieckTopology C) O) ⥤ D}
variable {rEpsilonPushforward : D ⥤ DerivedCategory
    (SheafOfModules.RingedSite.ringedSiteModuleCategory.{
      u, v, max (max u v) w, max (max u v) w}
      (⊥ : GrothendieckTopology C) O)}
variable (adj : epsilonPullback ⊣ rEpsilonPushforward)

end CategoryTheory.ModulesOnCategory.Chaotic.TopologyChange
