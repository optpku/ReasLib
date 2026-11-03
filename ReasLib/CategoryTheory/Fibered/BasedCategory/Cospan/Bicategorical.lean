/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.BasedCategory.Cospan.Basic
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Map.Coherence.Construction
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Bundled.Modification
import Mathlib.Tactic.CrossRefAttribute

/-!
# Bicategorical specialization of based cospan transformations

This file is the bridge from strong transformations internal to the bicategory of uniformly
sized based categories to the universe-polymorphic `BasedCospanTransform` owner.  The bridge is
one-way: generic pullback functoriality does not depend on bicategorical packaging.
-/

@[expose] public section

namespace CategoryTheory

open BasedFunctor
open scoped Bicategory Pseudofunctor.StrongTrans
open scoped CategoryTheory.Bicategory.CospanTransform

universe u v uB vB w' v' u'

variable {C : Type u} [Category.{v} C]
variable {X₁ Y₁ S₁ X₂ Y₂ S₂ : BasedCategory.{vB, uB} C}
variable {F₁ : X₁ ⥤ᵇ S₁} {G₁ : Y₁ ⥤ᵇ S₁}
variable {F₂ : X₂ ⥤ᵇ S₂} {G₂ : Y₂ ⥤ᵇ S₂}

namespace BasedCospanTransform.Bicategorical

section MapCoherence

variable {B : Type u'} [Bicategory.{w', v'} B]
variable {x y z x' y' z' x'' y'' z'' : B}
variable {f : x ⟶ z} {g : y ⟶ z}
variable {f' : x' ⟶ z'} {g' : y' ⟶ z'}
variable {f'' : x'' ⟶ z''} {g'' : y'' ⟶ z''}

end MapCoherence

end BasedCospanTransform.Bicategorical

namespace Bicategory.Cospan.Hom

variable {R S T : Bicategory.Cospan (BasedCategory.{vB, uB} C)}

end Bicategory.Cospan.Hom

namespace Bicategory.Cospan.Hom₂

variable {S T : Bicategory.Cospan (BasedCategory.{vB, uB} C)}

end Bicategory.Cospan.Hom₂

namespace Bicategory.Cospan

end Bicategory.Cospan

end CategoryTheory
