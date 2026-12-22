/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Sites.Sheaf
public import ReasLib.CategoryTheory.Sites.EnoughObjects
public import ReasLib.CategoryTheory.Sites.SheafifiedRepresentable
import ReasLib.CategoryTheory.Sites.SheafifiedRepresentable.Cover
public import ReasLib.CategoryTheory.Sites.FiniteRefinement
public import ReasLib.CategoryTheory.Sites.FilteredColimit.GlobalSections
public import ReasLib.CategoryTheory.Sites.SheafifiedRepresentable.Coproduct
public import ReasLib.CategoryTheory.Sites.SheafifiedRepresentable.Cover

/-!
# Quasi-compact test sets from representable sheaves

This file collects reusable finite-basis hypotheses producing a quasi-compact
test set of sheaves. The underlying coproduct is owned by the general
`sheafifiedRepresentableCoproduct` API; finiteness remains a property of the
families selected by this test-set construction.
-/

@[expose] public section

noncomputable section

universe u v

namespace CategoryTheory.GrothendieckTopology.QuasiCompact.TestSet

open Limits Sheaf SemiRepresentableFamily.Over

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable [HasWeakSheafify J (Type (max u v))]

/-- A sheaf is, up to isomorphism, a finite coproduct of sheafified
representables indexed by objects of `B`. -/
def isFiniteRepresentableCoproduct (B : Set C)
    (F : Sheaf J (Type (max u v))) : Prop :=
  ∃ 𝒰 : Limits.FormalCoproduct.{max u v} C, ∃ _ : Finite 𝒰.index,
    (∀ i : 𝒰.index, 𝒰.obj i ∈ B) ∧
      Nonempty (F ≅ J.sheafifiedRepresentableCoproduct 𝒰)

/-- The isomorphism-stable collection of finite coproducts of sheafified
representables indexed by `B`. -/
def finiteRepresentableCoproducts (B : Set C) :
    Set (Sheaf J (Type (max u v))) :=
  {F | isFiniteRepresentableCoproduct J B F}

/-- A basis whose finite representable coproducts test locally surjective maps
to the terminal sheaf and whose pairwise representable products are
quasi-compact. -/
class SurjectiveBasis (B : Set C) : Prop where
  /-- Locally surjective maps to the terminal sheaf admit a locally surjective
  map from a finite representable coproduct indexed by `B`. -/
  surjective_to_terminal {F : Sheaf J (Type (max u v))}
      (hF : Sheaf.IsLocallySurjective (terminal.from F)) :
      ∃ 𝒰 : Limits.FormalCoproduct.{max u v} C, ∃ _ : Finite 𝒰.index,
        (∀ i : 𝒰.index, 𝒰.obj i ∈ B) ∧
          ∃ κ : J.sheafifiedRepresentableCoproduct 𝒰 ⟶ F,
            Sheaf.IsLocallySurjective (κ ≫ terminal.from F)
  /-- Pairwise products of representables indexed by `B` are quasi-compact. -/
  product_quasiCompact {U V : C} (hU : U ∈ B) (hV : V ∈ B) :
    ((J.sheafifiedRepresentable U) ⨯
      (J.sheafifiedRepresentable V)).IsQuasiCompactObject

/-- A basis with a finite terminal cover, finite refinements by basis objects,
and finite product covers by basis objects. -/
class RefiningBasis (B : Set C) : Prop where
  /-- The terminal sheaf has a locally surjective finite representable cover
  indexed by `B`. -/
  terminal_surjection :
    ∃ 𝒰 : Limits.FormalCoproduct.{max u v} C, ∃ _ : Finite 𝒰.index,
      (∀ i : 𝒰.index, 𝒰.obj i ∈ B) ∧
        Sheaf.IsLocallySurjective
          (terminal.from (J.sheafifiedRepresentableCoproduct 𝒰))
  /-- Every cover of a basis object has a finite refinement by basis objects. -/
  cover_refinement {U : C} (hU : U ∈ B)
      (𝒰 : SemiRepresentableFamily.Over.{max u v} U) (h𝒰 : 𝒰.toSieve ∈ J U) :
      ∃ 𝒱 : SemiRepresentableFamily.Over.{max u v} U, ∃ _ : Finite 𝒱.index,
        ∃ _ : 𝒱 ⟶ 𝒰, 𝒱.toSieve ∈ J U ∧
          ∀ j : 𝒱.index, (𝒱.obj j).left ∈ B
  /-- Pairwise products of basis representables have finite locally surjective
  covers by basis representables. -/
  product_surjection {U V : C} (hU : U ∈ B) (hV : V ∈ B) :
    ∃ 𝒱 : Limits.FormalCoproduct.{max u v} C, ∃ _ : Finite 𝒱.index,
      ∃ f : ∀ i : 𝒱.index, 𝒱.obj i ⟶ U,
        ∃ g : ∀ i : 𝒱.index, 𝒱.obj i ⟶ V,
          (∀ i : 𝒱.index, 𝒱.obj i ∈ B) ∧
            Sheaf.IsLocallySurjective
              (prod.lift
                (Limits.Sigma.desc
                  (fun i : 𝒱.index ↦ J.sheafifiedRepresentableMap (f i)))
                (Limits.Sigma.desc
                  (fun i : 𝒱.index ↦ J.sheafifiedRepresentableMap (g i))))

/-- Products of sheafified representables of quasi-compact site objects are
quasi-compact in the sheaf category. -/
class QuasiCompactRepresentableProducts : Prop where
  /-- Quasi-compactness of pairwise products of quasi-compact representables. -/
  product_quasiCompact {U V : C}
      (hU : J.QuasiCompactObject U) (hV : J.QuasiCompactObject V) :
      ((J.sheafifiedRepresentable U) ⨯
        (J.sheafifiedRepresentable V)).IsQuasiCompactObject

/-- A quasi-compact terminal sheaf, enough quasi-compact site objects, and
quasi-compact pairwise representable products. -/
class GeneratorHypotheses : Prop where
  /-- The terminal sheaf is quasi-compact. -/
  topos_quasiCompact :
    (⊤_ (Sheaf J (Type (max u v)))).IsQuasiCompactObject
  /-- Quasi-compact objects cover the site. -/
  enough_quasiCompactObjects :
    J.HasEnoughObjectsWithProperty J.QuasiCompactObject
  /-- Products of quasi-compact representables are quasi-compact. -/
  quasiCompactRepresentableProducts :
    QuasiCompactRepresentableProducts J

end CategoryTheory.GrothendieckTopology.QuasiCompact.TestSet
