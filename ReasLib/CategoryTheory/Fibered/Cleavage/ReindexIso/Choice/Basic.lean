/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Fibered.Cleavage.ReindexIso.Composition
public import ReasLib.CategoryTheory.Fibered.Fiber.Hom
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Comparing reindexing for different cleavages

Any two strongly cartesian lifts of the same base arrow and codomain have canonically isomorphic
domains. This leaf packages that uniqueness comparison in the standard fiber, proves its
factorization and naturality interfaces, and assembles it into a natural isomorphism between the
two reindexing functors.
-/

@[expose] public section

universe vC vS uC uS

namespace CategoryTheory

open _root_.CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C]
variable {S : Type uS} [Category.{vS} S]

namespace Functor.Cleavage

variable {p : S ⥤ C}

/-- The ambient canonical isomorphism between the reindexing objects selected by two cleavages.
It is the domain comparison between their strongly cartesian arrows over the same base arrow. -/
noncomputable def Reindex.uniqueAmbientIso
    (chi₁ chi₂ : p.Cleavage) {U V : C} (f : V ⟶ U) (x : Fiber p U) :
    (chi₁.reindexObj f x).1 ≅ (chi₂.reindexObj f x).1 :=
  IsStronglyCartesian.DomainIso.ofBaseIso (g := Iso.refl V) p
    (Category.id_comp f).symm
    (chi₂.cartesianHom f x) (chi₁.cartesianHom f x)
    (chi₂.reindexLift f x).isStronglyCartesian
    (chi₁.reindexLift f x).isStronglyCartesian

/-- The forward ambient comparison between two cleavage choices lies over the identity of the
reindexing base object. -/
theorem Reindex.uniqueAmbientIso.hom.isHomLift
    (chi₁ chi₂ : p.Cleavage) {U V : C} (f : V ⟶ U) (x : Fiber p U) :
    p.IsHomLift (𝟙 V) (Reindex.uniqueAmbientIso chi₁ chi₂ f x).hom := by
  let : p.IsStronglyCartesian f (chi₁.cartesianHom f x) :=
    (chi₁.reindexLift f x).isStronglyCartesian
  let : p.IsStronglyCartesian f (chi₂.cartesianHom f x) :=
    (chi₂.reindexLift f x).isStronglyCartesian
  exact IsStronglyCartesian.domainUniqueUpToIso_inv_isHomLift p
    (g := Iso.refl V) (Category.id_comp f).symm
    (chi₂.cartesianHom f x) (chi₁.cartesianHom f x)

/-- The inverse ambient comparison between two cleavage choices lies over the identity of the
reindexing base object. -/
theorem Reindex.uniqueAmbientIso.inv.isHomLift
    (chi₁ chi₂ : p.Cleavage) {U V : C} (f : V ⟶ U) (x : Fiber p U) :
    p.IsHomLift (𝟙 V) (Reindex.uniqueAmbientIso chi₁ chi₂ f x).inv := by
  let : p.IsStronglyCartesian f (chi₁.cartesianHom f x) :=
    (chi₁.reindexLift f x).isStronglyCartesian
  let : p.IsStronglyCartesian f (chi₂.cartesianHom f x) :=
    (chi₂.reindexLift f x).isStronglyCartesian
  exact IsStronglyCartesian.domainUniqueUpToIso_hom_isHomLift p
    (g := Iso.refl V) (Category.id_comp f).symm
    (chi₂.cartesianHom f x) (chi₁.cartesianHom f x)

end Functor.Cleavage

end CategoryTheory
