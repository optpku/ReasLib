/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import ReasLib.CategoryTheory.Limits.FormalCoproduct.Map
import Mathlib.Tactic.CrossRefAttribute

/-!
# Singleton replacements of formal coproducts

This module turns an indexed formal coproduct into the singleton formal coproduct whose sole
member is the coproduct of its members.  The construction and its canonical map are independent
of sites, presheaves, and slice categories.
-/

@[expose] public section

universe w v u

namespace CategoryTheory
namespace Limits
namespace FormalCoproduct

noncomputable section

variable {C : Type u} [Category.{v} C]

/-- Replace a formal coproduct by the singleton family on the coproduct of its members. -/
def coproductSingleton (K : FormalCoproduct.{w} C) [HasCoproduct K.obj] :
    FormalCoproduct.{w} C where
  I := PUnit
  obj := fun _ ↦ ∐ K.obj

/-- The map between coproduct objects induced by a morphism of formal coproducts. -/
@[stacks 0DB0 "map on coproduct realizations"]
def coproductMap {K L : FormalCoproduct.{w} C} [HasCoproduct K.obj]
    [HasCoproduct L.obj] (φ : K ⟶ L) :
    (∐ K.obj) ⟶ ∐ L.obj :=
  Sigma.map' φ.f φ.φ

/-- The canonical map from a formal coproduct to its singleton coproduct replacement. -/
def toCoproductSingleton (K : FormalCoproduct.{w} C) [HasCoproduct K.obj] :
    K ⟶ coproductSingleton K where
  f := fun _ ↦ PUnit.unit
  φ := fun i ↦ Sigma.ι K.obj i

/-- The morphism between singleton replacements induced by a morphism of formal coproducts. -/
def coproductSingletonMap {K L : FormalCoproduct.{w} C} [HasCoproduct K.obj]
    [HasCoproduct L.obj] (φ : K ⟶ L) :
    coproductSingleton K ⟶ coproductSingleton L where
  f := fun _ ↦ PUnit.unit
  φ := fun _ ↦ coproductMap φ

/-- Transport the canonical map to the singleton replacement along a chosen equality with a
target formal coproduct. -/
def toCoproductSingletonOfEq (K L : FormalCoproduct.{w} C) [HasCoproduct K.obj]
    (hL : coproductSingleton K = L) :
    K ⟶ L :=
  toCoproductSingleton K ≫ eqToHom hL

end

end FormalCoproduct
end Limits
end CategoryTheory
