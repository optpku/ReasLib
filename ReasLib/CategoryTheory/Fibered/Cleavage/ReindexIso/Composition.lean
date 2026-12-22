/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Fibered.Cleavage.Basic.Reindex.Functor
public import ReasLib.CategoryTheory.Fibered.StronglyCartesian.Comparison
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Composition comparisons for cleavage reindexing

This leaf owns the canonical comparison between direct reindexing along a composite and
successive reindexing, together with its factorization, naturality, and uniqueness interfaces.
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open _root_.CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C]
variable {S : Type u₂} [Category.{v₂} S]

namespace Functor.Cleavage

variable {p : S ⥤ C} (χ : p.Cleavage)

/-- The ambient-domain comparison underlying the composition reindexing component.

It compares the direct chosen lift over `g ≫ f` with the composite of the chosen lifts over `g`
and `f`, using the canonical strongly-cartesian domain comparison over `Iso.refl W`. -/
noncomputable abbrev Reindex.compAmbientIso
    {U V W : C} (f : V ⟶ U) (g : W ⟶ V) (x : Fiber p U) :
    ((g ≫ f)⁎[χ] x).1 ≅ (g⁎[χ] (f⁎[χ] x)).1 :=
  IsStronglyCartesian.DomainIso.ofBaseIso (g := Iso.refl W) p
    (Category.id_comp (g ≫ f)).symm
    (χ.cartesianHom g (f⁎[χ] x) ≫ χ.cartesianHom f x)
    (χ.cartesianHom (g ≫ f) x)
    (@IsStronglyCartesian.comp C S _ _ p W V U
      (g⁎[χ] (f⁎[χ] x)).1 (f⁎[χ] x).1 x.1 g f
      (χ.cartesianHom g (f⁎[χ] x)) (χ.cartesianHom f x)
      (χ.reindexLift g (f⁎[χ] x)).isStronglyCartesian
      (χ.reindexLift f x).isStronglyCartesian)
    (χ.reindexLift (g ≫ f) x).isStronglyCartesian

/-- The forward ambient composition comparison lies over `𝟙 W`. -/
theorem Reindex.compAmbientIso.hom.isHomLift
    {U V W : C} (f : V ⟶ U) (g : W ⟶ V) (x : Fiber p U) :
    p.IsHomLift (𝟙 W) (Reindex.compAmbientIso χ f g x).hom := by
  let : p.IsStronglyCartesian f (χ.cartesianHom f x) :=
    (χ.reindexLift f x).isStronglyCartesian
  let : p.IsStronglyCartesian g (χ.cartesianHom g (f⁎[χ] x)) :=
    (χ.reindexLift g (f⁎[χ] x)).isStronglyCartesian
  let : p.IsStronglyCartesian (g ≫ f) (χ.cartesianHom (g ≫ f) x) :=
    (χ.reindexLift (g ≫ f) x).isStronglyCartesian
  exact IsStronglyCartesian.domainUniqueUpToIso_inv_isHomLift p
    (g := Iso.refl W) (Category.id_comp (g ≫ f)).symm
    (χ.cartesianHom g (f⁎[χ] x) ≫ χ.cartesianHom f x)
    (χ.cartesianHom (g ≫ f) x)

/-- The inverse ambient composition comparison lies over `𝟙 W`. -/
theorem Reindex.compAmbientIso.inv.isHomLift
    {U V W : C} (f : V ⟶ U) (g : W ⟶ V) (x : Fiber p U) :
    p.IsHomLift (𝟙 W) (Reindex.compAmbientIso χ f g x).inv := by
  let := Reindex.compAmbientIso.hom.isHomLift χ f g x
  exact IsHomLift.lift_id_inv p W (Reindex.compAmbientIso χ f g x)

/-- The component at `x` of the composition comparison
`(g ≫ f)⁎[χ] x ≅ g⁎[χ] (f⁎[χ] x)`. -/
noncomputable def Reindex.compIsoApp
    {U V W : C} (f : V ⟶ U) (g : W ⟶ V) (x : Fiber p U) :
    (g ≫ f)⁎[χ] x ≅ g⁎[χ] (f⁎[χ] x) :=
  { hom :=
      ⟨(Reindex.compAmbientIso χ f g x).hom,
        Reindex.compAmbientIso.hom.isHomLift χ f g x⟩
    inv :=
      ⟨(Reindex.compAmbientIso χ f g x).inv,
        Reindex.compAmbientIso.inv.isHomLift χ f g x⟩
    hom_inv_id := Fiber.hom_ext (Reindex.compAmbientIso χ f g x).hom_inv_id
    inv_hom_id := Fiber.hom_ext (Reindex.compAmbientIso χ f g x).inv_hom_id }

/-- The forward composition-comparison component factors the iterated cartesian arrow through
the chosen cartesian arrow over the composite. -/
@[reassoc]
theorem Reindex.compIsoApp.hom.fac
    {U V W : C} (f : V ⟶ U) (g : W ⟶ V) (x : Fiber p U) :
    (Reindex.compIsoApp χ f g x).hom.1 ≫
        χ.cartesianHom g (f⁎[χ] x) ≫ χ.cartesianHom f x =
      χ.cartesianHom (g ≫ f) x := by
  let : p.IsStronglyCartesian f (χ.cartesianHom f x) :=
    (χ.reindexLift f x).isStronglyCartesian
  let : p.IsStronglyCartesian g (χ.cartesianHom g (f⁎[χ] x)) :=
    (χ.reindexLift g (f⁎[χ] x)).isStronglyCartesian
  let : p.IsStronglyCartesian (g ≫ f) (χ.cartesianHom (g ≫ f) x) :=
    (χ.reindexLift (g ≫ f) x).isStronglyCartesian
  change IsStronglyCartesian.map p (g ≫ f)
      (χ.cartesianHom g (f⁎[χ] x) ≫ χ.cartesianHom f x)
      (Category.id_comp (g ≫ f)).symm (χ.cartesianHom (g ≫ f) x) ≫
        (χ.cartesianHom g (f⁎[χ] x) ≫ χ.cartesianHom f x) = _
  exact IsStronglyCartesian.fac p _ _ _ _

/-- The inverse composition-comparison component factors the chosen composite pullback map
through the iterated pullback maps. -/
@[reassoc]
theorem Reindex.compIsoApp.inv.fac
    {U V W : C} (f : V ⟶ U) (g : W ⟶ V) (x : Fiber p U) :
    (Reindex.compIsoApp χ f g x).inv.1 ≫ χ.cartesianHom (g ≫ f) x =
      χ.cartesianHom g (f⁎[χ] x) ≫ χ.cartesianHom f x := by
  rw [← Reindex.compIsoApp.hom.fac χ f g x]
  change (Reindex.compAmbientIso χ f g x).inv ≫
      (Reindex.compAmbientIso χ f g x).hom ≫
        χ.cartesianHom g (f⁎[χ] x) ≫ χ.cartesianHom f x = _
  simp only [Iso.inv_hom_id_assoc]

/-- Cancel the iterated cartesian arrow among morphisms in its source fiber. -/
private theorem comp_hom_ext
    {U V W : C} (f : V ⟶ U) (g : W ⟶ V) (x : Fiber p U)
    {z : Fiber p W} {φ ψ : z ⟶ g⁎[χ] (f⁎[χ] x)}
    (h : φ.1 ≫ χ.cartesianHom g (f⁎[χ] x) ≫ χ.cartesianHom f x =
      ψ.1 ≫ χ.cartesianHom g (f⁎[χ] x) ≫ χ.cartesianHom f x) : φ = ψ := by
  let : p.IsStronglyCartesian f (χ.cartesianHom f x) :=
    (χ.reindexLift f x).isStronglyCartesian
  let : p.IsStronglyCartesian g (χ.cartesianHom g (f⁎[χ] x)) :=
    (χ.reindexLift g (f⁎[χ] x)).isStronglyCartesian
  let := φ.2
  let := ψ.2
  apply Fiber.hom_ext
  exact IsCartesian.ext p (g ≫ f)
    (χ.cartesianHom g (f⁎[χ] x) ≫ χ.cartesianHom f x) φ.1 ψ.1 h

end Functor.Cleavage

end CategoryTheory
