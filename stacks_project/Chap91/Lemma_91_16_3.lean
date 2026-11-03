/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Tensor.Connectivity
import StacksCheckRecall

/-!
# Induced maps after derived tensor with a sheaf

Derived tensoring with a module sheaf preserves both upper cohomological connectivity
conditions for maps between bounded-above derived module objects.
-/

@[expose] public section

open CategoryTheory DerivedCategory
open SheafOfModules.RingedSite (ringedSiteModuleCategory)



noncomputable section

universe u v w

-- Local instance justification (defeq pin): the complete expected types use the same
-- standard derived-category model as `ModuleDerived` and the canonical tensor owner.
-- `moduleCategoryHasDerivedCategory` unfolds to `moduleCat_hasDerivedCategory` at
-- `ofCommRingSheaf J O`; its site-indexed head lets instance synthesis recover J and O.
-- Local instance justification (defeq pin): the site-indexed standard model aligns ModuleDerived, cohomologySheafMap, singleFunctor, and derived tensoring while recovering J and O.

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [UnivLE.{max u v, w}]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable (O : Sheaf J CommRingCat.{w})

/- Lemma 91.16.3 (1): derived tensor with a module sheaf preserves cohomological
isomorphisms in degrees at least n for morphisms in D⁻(𝒪). -/

/- Lemma 91.16.3 (2): derived tensor with a module sheaf preserves cohomological
isomorphisms above n and an epimorphism at n for morphisms in D⁻(𝒪). -/

