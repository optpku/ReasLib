/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.LocallyQuasiCoherent.Properties
import StacksCheckRecall

/-!
# Locally quasi-coherent étale modules

The five closure properties and their canonical categorical consequences.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalClosed
  CategoryTheory.ObjectProperty
open AlgebraicGeometry AlgebraicGeometry.GroupoidsOver
open SheafOfModules.RingedSite (ringedSiteModuleCategory)

noncomputable section

universe u v w

variable {S : Scheme.{u}}

/- Lemma 96.12.4 (1): locally quasi-coherent modules are closed under ambient colimits. -/

section Colimits

variable (X : GroupoidsOver S) (J : Type v) [Category.{w} J]
  [HasColimitsOfShape J AddCommGrpCat.{u}]

end Colimits

section ColimitComparison

variable {X : GroupoidsOver S} {J : Type v} [Category.{w} J]

end ColimitComparison

/- Lemma 96.12.4 (2): locally quasi-coherent modules form an abelian full subcategory,
with ambient kernels and cokernels and exact inclusion. -/

variable (X : GroupoidsOver S)

/- Lemma 96.12.4 (3): in a short exact sequence, local quasi-coherence satisfies
all three two-out-of-three implications. -/

/- Lemma 96.12.4 (4): the ambient tensor product preserves local quasi-coherence. -/

/- Lemma 96.12.4 (5): internal Hom from a finitely presented locally quasi-coherent
module to a locally quasi-coherent module is locally quasi-coherent. -/

