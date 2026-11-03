/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import ReasLib.Algebra.Homology.DerivedCategory.AddCommGrpCat
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Naturality
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Additive
public import ReasLib.CategoryTheory.Sites.Cohomology.Presheaf.Derived
public import ReasLib.CategoryTheory.Sites.ConstantSheaf.Integer
public import ReasLib.CategoryTheory.Sites.Presheaf.Terminal
public import ReasLib.CategoryTheory.Functor.FreeAbelian
public import ReasLib.CategoryTheory.Sites.Derived.InverseImage
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Composition.BoundedBelow
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Bounded.RightDerived
public import ReasLib.CategoryTheory.Sites.GlobalSections.Hom
public import ReasLib.CategoryTheory.Sites.Localization.Presheaf
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived comparisons for a hypercovering of a presheaf

Canonical `D⁺` comparison morphisms identify cohomology over a presheaf `G`, cohomology on
`C / G`, and cohomology on the total site of a hypercovering of `G`. Site-level `RΓ` is the
bounded derived functor of `Sheaf.Γ`; Hom out of the constant integer sheaf is only an internal
bridge into that universe of morphism groups.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Functor

noncomputable section

universe w v u

namespace CategoryTheory.Sheaf.CohomologyOverPresheaf

variable {C : Type u} [Category.{v} C]
variable (J : GrothendieckTopology C)
variable [HasEqualizers C] [HasPullbacks C]
variable (G : Cᵒᵖ ⥤ Type (max w v))

variable [HasSheafify J AddCommGrpCat.{max w v}]
variable [HasWeakSheafify (Presheaf.localizationSite J G) AddCommGrpCat.{max w v}]
variable [HasSheafify (Presheaf.localizationSite J G) AddCommGrpCat.{max w v}]
variable [HasGlobalSectionsFunctor (Presheaf.localizationSite J G) AddCommGrpCat.{max w v}]
variable [∀ P : (G.Elementsᵒᵖ)ᵒᵖ ⥤ AddCommGrpCat.{max w v},
    (Presheaf.localizationForget G).op.HasPointwiseRightKanExtension P]

variable [HasDerivedCategory.{max u v w} (Sheaf J AddCommGrpCat.{max w v})]
variable [HasDerivedCategory.{max u v w} AddCommGrpCat.{max u v w}]
variable [(homFunctor.{w, v, u} J G).toBoundedBelowDerived.HasRightDerivedFunctor
    (HomotopyCategory.Plus.quasiIso (Sheaf J AddCommGrpCat.{max w v}))]

variable [HasDerivedCategory.{max u v w}
    (Sheaf (Presheaf.localizationSite J G) AddCommGrpCat.{max w v})]

variable [(globalSectionsHomFunctor.{max w v} (Presheaf.localizationSite J G)).toBoundedBelowDerived.HasRightDerivedFunctor
    (HomotopyCategory.Plus.quasiIso
      (Sheaf (Presheaf.localizationSite J G) AddCommGrpCat.{max w v}))]

end CategoryTheory.Sheaf.CohomologyOverPresheaf
