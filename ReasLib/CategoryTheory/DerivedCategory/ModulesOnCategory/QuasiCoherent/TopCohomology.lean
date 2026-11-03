/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Localization
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import ReasLib.CategoryTheory.DerivedCategory.ModulesOnCategory.QuasiCoherent.Chaotic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Top cohomology of a bounded-above quasi-coherent object

This file relates canonical quasi-coherence in the derived category to ordinary
quasi-coherence of the highest potentially nonzero cohomology sheaf.  The canonical
`DerivedCategory.IsLE` formulation is accompanied by the pointwise vanishing formulation used
in the source statement.
-/

@[expose] public section

-- Keep these operations on the already specified canonical derived-category model.
-- Local instance justification (defeq pin): the ringed-site and commutative-ring-sheaf presentations below denote the same standard quotient; enable both existing reducible presentation owners so their Q objects share that model.

noncomputable section

-- Local instance justification (defeq pin): the generic ringed-site ModuleCat derived owner is
-- required by the derived-category APIs in this presentation.

open CategoryTheory Limits
open ComplexShape Opposite
open SheafOfModules.RingedSite

universe u v w

namespace CategoryTheory.ModulesOnCategory

variable {C : Type u} [Category.{v} C]
variable (𝒪 : Sheaf (⊥ : GrothendieckTopology C) CommRingCat.{max (max u v) w})
variable [((⊥ : GrothendieckTopology C)).HasSheafCompose
  (forget₂ CommRingCat.{max (max u v) w} RingCat.{max (max u v) w})]
variable [∀ X : C, HasWeakSheafify ((⊥ : GrothendieckTopology C).over X)
  AddCommGrpCat.{max (max u v) w}]
variable [∀ X : C, ((⊥ : GrothendieckTopology C).over X).WEqualsLocallyBijective
  AddCommGrpCat.{max (max u v) w}]

end CategoryTheory.ModulesOnCategory
