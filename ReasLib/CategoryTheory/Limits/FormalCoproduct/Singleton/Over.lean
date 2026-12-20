/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Limits.FormalCoproduct.Over
public import ReasLib.CategoryTheory.Limits.FormalCoproduct.Singleton

/-!
# Singleton replacements of fixed-target formal coproducts

This module gives the singleton-coproduct replacement for formal coproducts in a slice category.
It only assumes a coproduct of the underlying source objects, and constructs the induced arrow to
the fixed target directly.
-/

@[expose] public section

noncomputable section

universe w v u

namespace CategoryTheory
namespace Limits
namespace FormalCoproduct
namespace Over

variable {C : Type u} [Category.{v} C]

/-- Replace a fixed-target formal coproduct by the singleton family on the coproduct of its source
objects, equipped with the induced arrow to the common target. -/
def coproductSingleton {X : C} (K : FormalCoproduct.{w} (CategoryTheory.Over X))
    [HasCoproduct (fun i ↦ (K.obj i).left)] :
    FormalCoproduct.{w} (CategoryTheory.Over X) :=
  ofArrows
    (fun _ : PUnit ↦ ∐ fun i ↦ (K.obj i).left)
    (fun _ ↦ Sigma.desc fun i ↦ (K.obj i).hom)

/-- The underlying coproduct map induced by a fixed-target formal-coproduct morphism. -/
def coproductSingletonMapLeft {X : C}
    {K L : FormalCoproduct.{w} (CategoryTheory.Over X)}
    [HasCoproduct (fun i ↦ (K.obj i).left)] [HasCoproduct (fun i ↦ (L.obj i).left)]
    (φ : K ⟶ L) :
    (∐ fun i ↦ (K.obj i).left) ⟶ ∐ fun i ↦ (L.obj i).left :=
  Sigma.map' φ.f fun i ↦ (φ.φ i).left

/-- The canonical fixed-target map from a family to its singleton-coproduct replacement. -/
def toCoproductSingleton {X : C} (K : FormalCoproduct.{w} (CategoryTheory.Over X))
    [HasCoproduct (fun i ↦ (K.obj i).left)] :
    K ⟶ coproductSingleton K where
  f := fun _ ↦ PUnit.unit
  φ := fun i ↦
    CategoryTheory.Over.homMk
      (Sigma.ι (fun j ↦ (K.obj j).left) i)
      (Sigma.ι_comp_desc (fun j ↦ (K.obj j).hom) i)

/-- Transport the canonical fixed-target singleton map along a chosen equality with a target
formal coproduct. -/
def toCoproductSingletonOfEq {X : C}
    (K L : FormalCoproduct.{w} (CategoryTheory.Over X))
    [HasCoproduct (fun i ↦ (K.obj i).left)] (hL : coproductSingleton K = L) :
    K ⟶ L :=
  toCoproductSingleton K ≫ eqToHom hL

end Over
end FormalCoproduct
end Limits
end CategoryTheory
