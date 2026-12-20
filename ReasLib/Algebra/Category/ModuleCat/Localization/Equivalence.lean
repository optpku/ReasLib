/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Algebra/Category/ModuleCat/Localization.lean
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Localization
public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
public import Mathlib.RingTheory.Localization.Module
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Restrict
import Mathlib.Tactic.CrossRefAttribute

/-!
# Modules over a Localization

Modules over any localization of `R` at `S` are equivalent to the `R`-modules
on which every element of `S` acts invertibly.

@stack 07JY
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace ModuleCat.Localization

variable {R : Type u} [CommRing R]

/-- The property that every element of `S` acts invertibly on an `R`-module. -/
@[stacks 07JY "modules inverting a submonoid"]
def inverting (S : Submonoid R) : ObjectProperty (ModuleCat.{v} R) :=
  fun M ↦ ∀ s : S, IsUnit (algebraMap R (Module.End R M) s)

/-- The full subcategory of modules on which every element of `S` acts invertibly. -/
@[stacks 07JY "modules inverting a submonoid"]
abbrev Inverting (S : Submonoid R) :=
  (inverting.{u, v} S).FullSubcategory

/-- The identity is a localization map exactly when all denominators act invertibly. -/
@[stacks 07JY "identity localized-module criterion"]
theorem isLocalizedModule_id_iff (S : Submonoid R) (M : ModuleCat.{v} R) :
    IsLocalizedModule S (LinearMap.id : M →ₗ[R] M) ↔ inverting S M :=
  by
    constructor
    · intro h
      exact h.map_units
    · intro h
      exact
        { map_units := h
          surj := fun m ↦ ⟨(m, 1), by simp⟩
          exists_of_eq := fun h ↦ ⟨1, by simpa using h⟩ }

/-- Invertibility of the `S`-action is invariant under module isomorphism. -/
@[stacks 07JY "invertible action isomorphism invariance"]
instance inverting.isClosedUnderIsomorphisms (S : Submonoid R) :
    (inverting.{u, v} S).IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX s := by
    refine (Module.End.isUnit_iff _).2 ?_
    have hs := (Module.End.isUnit_iff _).1 (hX s)
    constructor
    · intro y₁ y₂ hy
      apply e.symm.toLinearEquiv.injective
      apply hs.1
      simpa using congr_arg e.symm.toLinearEquiv hy
    · intro y
      obtain ⟨x, hx⟩ := hs.2 (e.symm.toLinearEquiv y)
      refine ⟨e.toLinearEquiv x, ?_⟩
      apply e.symm.toLinearEquiv.injective
      simpa using hx

variable (S : Submonoid R) (A : Type w)
variable [CommRing A] [Algebra R A] [IsLocalization S A]

/-- Restriction from a localization lands in modules inverting `S`. -/
@[stacks 07JY "localized module restricts to invertible action"]
theorem restrict_obj_mem (M : ModuleCat.{v} A) :
    inverting S ((ModuleCat.restrictScalars (algebraMap R A)).obj M) :=
  (isLocalizedModule_id_iff S _).1 (isLocalizedModule_id S M A)

/-- Restriction of scalars, with codomain narrowed to modules inverting `S`. -/
@[stacks 07JY "restriction to modules inverting the denominators"]
noncomputable abbrev restrict :
    ModuleCat.{v} A ⥤ Inverting.{u, v} S :=
  (inverting S).lift
    (ModuleCat.restrictScalars (algebraMap R A))
    (restrict_obj_mem S A)

namespace restrict

/-- Forgetting the invertibility witness recovers ordinary restriction of scalars. -/
@[simp, stacks 07JY "restriction followed by inclusion"]
theorem comp_ι :
    restrict.{u, v, w} S A ⋙ (inverting S).ι =
      ModuleCat.restrictScalars (algebraMap R A) :=
  rfl

/-- Every module inverting `S` comes from a module over the localization. -/
@[stacks 07JY "essential surjectivity of localization restriction"]
instance essSurj : (restrict.{u, v, w} S A).EssSurj where
  mem_essImage := by
    intro M
    let : IsLocalizedModule S (LinearMap.id : M.obj →ₗ[R] M.obj) :=
      (isLocalizedModule_id_iff S M.obj).2 M.property
    let : Module A M.obj :=
      IsLocalizedModule.module S (LinearMap.id : M.obj →ₗ[R] M.obj)
    let : IsScalarTower R A M.obj :=
      IsLocalizedModule.isScalarTower_module S
        (LinearMap.id : M.obj →ₗ[R] M.obj)
    refine ⟨ModuleCat.of A M.obj, ?_⟩
    refine ⟨(inverting S).isoMk ?_⟩
    exact
      { hom := ConcreteCategory.ofHom
          { toFun := fun x ↦ x
            map_add' := by intro x y; rfl
            map_smul' := by
              intro r x
              change (algebraMap R A r) • (show M.obj from x) =
                r • (show M.obj from x)
              exact IsScalarTower.algebraMap_smul A r (show M.obj from x) }
        inv := ConcreteCategory.ofHom
          { toFun := fun x ↦ x
            map_add' := by intro x y; rfl
            map_smul' := by
              intro r x
              change r • x = (algebraMap R A r) • x
              exact (IsScalarTower.algebraMap_smul A r x).symm } }

/-- Denominators act invertibly on every restricted module. -/
@[stacks 07JY "denominators act invertibly after restriction"]
theorem obj_isUnit (M : ModuleCat.{v} A) (s : S) :
    IsUnit
      (algebraMap R
        (Module.End R ((restrict S A).obj M).obj) s) :=
  ((restrict S A).obj M).property s

end restrict

/-- Every map of restricted modules lifts uniquely to a map over the localization. -/
instance restrict.full : (restrict.{u, v, w} S A).Full where
  map_surjective {M N} f := by
    let g : M →ₗ[R] N := f.hom.hom
    exact ⟨ModuleCat.ofHom (g.extendScalarsOfIsLocalization S A), rfl⟩

/-- Restriction is an equivalence for every model of the localized ring,
without a size restriction on the ring of scalars. -/
instance restrict.isEquivalence : (restrict.{u, v, w} S A).IsEquivalence := {}

end ModuleCat.Localization

noncomputable section

namespace ModuleCat.Localization

variable {R : Type u} [CommRing R] (S : Submonoid R)

/-- `localizedModuleFunctor` restricted to the subcategory. -/
@[implicit_reducible]
def localize [Small.{v, u} R] :
    Inverting S ⥤ ModuleCat.{v} (Localization S) :=
  (inverting S).ι ⋙ localizedModuleFunctor S

theorem isUnit_scalar_of_tower (R₀ : Type*) [CommSemiring R₀] [Algebra R R₀]
    [IsLocalization S R₀] (N : Type*) [AddCommGroup N] [Module R N]
    [Module R₀ N] [IsScalarTower R R₀ N] (s : S) :
    IsUnit (algebraMap R (Module.End R N) s) := by
  rw [← (Algebra.lsmul R (A := R₀) R N).commutes]
  exact (IsLocalization.map_units R₀ s).map _

/-- The identity map as an `R`-linear equivalence between a module with its scalars
restricted along `algebraMap R A` and the same module with a compatible `R`-action:
the restricted action agrees with the given one by the scalar tower. -/
def restrictScalarsAlgebraMapEquiv {A : Type*} [CommRing A] [Algebra R A]
    (M : ModuleCat.{v} A) [Module R M] [IsScalarTower R A M] :
    ((restrictScalars (algebraMap R A)).obj M : Type v) ≃ₗ[R] M where
  __ := AddEquiv.refl _
  map_smul' r _ := algebraMap_smul A r _

@[simp] lemma restrictScalarsAlgebraMapEquiv_apply {A : Type*} [CommRing A] [Algebra R A]
    (M : ModuleCat.{v} A) [Module R M] [IsScalarTower R A M]
    (x : ((restrictScalars (algebraMap R A)).obj M : Type v)) :
    restrictScalarsAlgebraMapEquiv (R := R) M x = x := rfl

@[simp] lemma restrictScalarsAlgebraMapEquiv_symm_apply {A : Type*} [CommRing A] [Algebra R A]
    (M : ModuleCat.{v} A) [Module R M] [IsScalarTower R A M] (x : M) :
    (restrictScalarsAlgebraMapEquiv (R := R) M).symm x = x := rfl

/-- `restrictScalarsAlgebraMapEquiv` as an isomorphism in `ModuleCat R`. -/
def restrictScalarsAlgebraMapIso {A : Type*} [CommRing A] [Algebra R A]
    (M : ModuleCat.{v} A) [Module R M] [IsScalarTower R A M] :
    (restrictScalars (algebraMap R A)).obj M ≅ of R M :=
  LinearEquiv.toModuleIso (restrictScalarsAlgebraMapEquiv M)

/-- Localizing and then restricting recovers a module already inverting the denominators. -/
def localizeRestrictIso [Small.{v, u} R]
    (X : Inverting S) :
    (localize S ⋙ restrict S (Localization S)).obj X ≅ X :=
  have := (isLocalizedModule_id_iff S X.obj).2 X.property
  (inverting S).isoMk <|
    restrictScalarsAlgebraMapIso (X.obj.localizedModule S) ≪≫
      LinearEquiv.toModuleIso
        (IsLocalizedModule.linearEquiv S (X.obj.localizedModuleMkLinearMap S)
          (LinearMap.id : X.obj →ₗ[R] X.obj))

/-- The localization map on an object of the full subcategory. -/
noncomputable def unitMkLinearMap [Small.{v, u} R] (X : Inverting S) :
    X.obj →ₗ[R] ((localize S ⋙
      restrict S (Localization S)).obj X).obj :=
  (restrictScalarsAlgebraMapEquiv (X.obj.localizedModule S)).symm.toLinearMap ∘ₗ
    X.obj.localizedModuleMkLinearMap S

instance isLocalizedModule_unit [Small.{v, u} R] (X : Inverting S) :
    IsLocalizedModule S (unitMkLinearMap S X) :=
  inferInstanceAs (IsLocalizedModule S
    ((restrictScalarsAlgebraMapEquiv (X.obj.localizedModule S)).symm.toLinearMap ∘ₗ
      X.obj.localizedModuleMkLinearMap S))

/-- `localize ⋙
restrict` applied to `f` sends `unitMk x` to `unitMk (f x)`. -/
lemma localize_restrict_map_unit [Small.{v, u} R]
    {X Y : Inverting S} (f : X ⟶ Y) (x : X.obj) :
    ((localize S ⋙ restrict S (Localization S)).map
        f).hom.hom (unitMkLinearMap S X x) =
      unitMkLinearMap S Y (f.hom.hom x) :=
  IsLocalizedModule.map_apply S (X.obj.localizedModuleMkLinearMap S)
    (Y.obj.localizedModuleMkLinearMap S) f.hom.hom x

/-- The unit component sends `unitMk x` to `x`. -/
lemma localizeRestrictIso_hom_unit [Small.{v, u} R]
    (X : Inverting S) (x : X.obj) :
    (localizeRestrictIso S X).hom.hom.hom (unitMkLinearMap S X x) = x := by
  have := (isLocalizedModule_id_iff S X.obj).2 X.property
  exact IsLocalizedModule.linearEquiv_apply S (X.obj.localizedModuleMkLinearMap S)
    (LinearMap.id : X.obj →ₗ[R] X.obj) x

lemma localizeRestrictIso_naturality [Small.{v, u} R]
    {X Y : Inverting S} (f : X ⟶ Y) :
    (localize S ⋙ restrict S (Localization S)).map f ≫
        (localizeRestrictIso S Y).hom =
      (localizeRestrictIso S X).hom ≫ f := by
  have := (isLocalizedModule_id_iff S Y.obj).2 Y.property
  apply InducedCategory.Hom.ext
  apply ModuleCat.hom_ext
  apply IsLocalizedModule.linearMap_ext S (unitMkLinearMap S X)
    (LinearMap.id : Y.obj →ₗ[R] Y.obj)
  ext x
  simp [-Functor.comp_map, -Functor.comp_obj, localize_restrict_map_unit,
    localizeRestrictIso_hom_unit]

/-- A restricted module is already local. -/
theorem isLocalizedModule_restrict_id (M : ModuleCat.{v} (Localization S)) :
    IsLocalizedModule S
      (LinearMap.id :
        ((restrictScalars (algebraMap R (Localization S))).obj M : Type v) →ₗ[R]
          ((restrictScalars (algebraMap R (Localization S))).obj M : Type v)) :=
  isLocalizedModule_id S M (Localization S)

/-- Counit component: localizing the restriction of a `Localization S`-module `M`
recovers `M`, since `id : (restrict M) →ₗ[R] M` is itself a localization map. -/
def restrictLocalizeIso [Small.{v, u} R] (M : ModuleCat.{v} (Localization S)) :
    (restrict S (Localization S) ⋙ localize S).obj M ≅ M :=
  have := isLocalizedModule_restrict_id S M
  LinearEquiv.toModuleIso
    ((IsLocalizedModule.linearEquiv S
        (((restrictScalars (algebraMap R (Localization S))).obj M).localizedModuleMkLinearMap S)
        (LinearMap.id :
          ((restrictScalars (algebraMap R (Localization S))).obj M : Type v) →ₗ[R] _)
      ).extendScalarsOfIsLocalization S (Localization S))

/-- The `R`-module structure on the underlying type of `(restrict S (Localization S) ⋙
localize S).obj M`, given by the `R`-module structure on the
localized module.  Registered at the composite-functor spelling so that instance search
succeeds on the objects appearing in the counit naturality statement. -/
noncomputable instance instModuleRestrictLocalize [Small.{v, u} R] (M : ModuleCat.{v} (Localization S)) :
    Module R ((restrict S (Localization S) ⋙
      localize S).obj M : Type v) :=
  inferInstanceAs (Module R
    (((restrictScalars (algebraMap R (Localization S))).obj M).localizedModule S))

instance instIsScalarTowerRestrictLocalize [Small.{v, u} R] (M : ModuleCat.{v} (Localization S)) :
    IsScalarTower R (Localization S) ((restrict S (Localization S) ⋙
      localize S).obj M : Type v) :=
  inferInstanceAs (IsScalarTower R (Localization S)
    (((restrictScalars (algebraMap R (Localization S))).obj M).localizedModule S))

/-- The localization map on the restriction of a localized module. -/
noncomputable def counitMkLinearMap [Small.{v, u} R] (M : ModuleCat.{v} (Localization S)) :
    ((restrictScalars (algebraMap R (Localization S))).obj M : Type v) →ₗ[R]
    ((restrict S (Localization S) ⋙ localize S).obj M : Type v) :=
  ((restrictScalars (algebraMap R (Localization S))).obj M).localizedModuleMkLinearMap S

instance isLocalizedModule_counit [Small.{v, u} R] (M : ModuleCat.{v} (Localization S)) :
    IsLocalizedModule S (counitMkLinearMap S M) :=
  inferInstanceAs (IsLocalizedModule S
    (((restrictScalars (algebraMap R (Localization S))).obj M).localizedModuleMkLinearMap S))

lemma restrict_localize_map_counit [Small.{v, u} R]
    {M N : ModuleCat.{v} (Localization S)} (g : M ⟶ N)
    (x : ((restrictScalars (algebraMap R (Localization S))).obj M : Type v)) :
    ((restrict S (Localization S) ⋙ localize S).map g).hom
        (counitMkLinearMap S M x) =
      counitMkLinearMap S N
        (((restrictScalars (algebraMap R (Localization S))).map g).hom x) :=
  IsLocalizedModule.map_apply S
    (((restrictScalars (algebraMap R (Localization S))).obj M).localizedModuleMkLinearMap S)
    (((restrictScalars (algebraMap R (Localization S))).obj N).localizedModuleMkLinearMap S)
    ((restrictScalars (algebraMap R (Localization S))).map g).hom x

lemma restrictLocalizeIso_hom_counit [Small.{v, u} R]
    (M : ModuleCat.{v} (Localization S))
    (x : ((restrictScalars (algebraMap R (Localization S))).obj M : Type v)) :
    (restrictLocalizeIso S M).hom.hom (counitMkLinearMap S M x) = x :=
  have := isLocalizedModule_restrict_id S M
  IsLocalizedModule.linearEquiv_apply S
    (((restrictScalars (algebraMap R (Localization S))).obj M).localizedModuleMkLinearMap S)
    (LinearMap.id :
      ((restrictScalars (algebraMap R (Localization S))).obj M : Type v) →ₗ[R] _) x

@[simp]
lemma restrictScalars_algebraMap_map_hom_apply {M N : ModuleCat.{v} (Localization S)}
    (g : M ⟶ N) (x : ((restrictScalars (algebraMap R (Localization S))).obj M : Type v)) :
    ((restrictScalars (algebraMap R (Localization S))).map g).hom x = g.hom x := rfl

lemma restrict_localize_hom_ext [Small.{v, u} R]
    {M Z : ModuleCat.{v} (Localization S)}
    {a b : (restrict S (Localization S) ⋙ localize S).obj M ⟶ Z}
    (h : ∀ x, a.hom (counitMkLinearMap S M x) = b.hom (counitMkLinearMap S M x)) : a = b := by
  have : IsLocalizedModule S (LinearMap.id (M := Z)) := isLocalizedModule_id S _ (Localization S)
  refine ModuleCat.hom_ext (LinearMap.restrictScalars_injective R <| IsLocalizedModule.linearMap_ext
    S (counitMkLinearMap S M) LinearMap.id ?_)
  simpa [LinearMap.ext_iff] using h

lemma restrictLocalizeIso_naturality [Small.{v, u} R]
      {M N : ModuleCat.{v} (Localization S)} (g : M ⟶ N) :
      (restrict S (Localization S) ⋙ localize S).map g ≫
        (restrictLocalizeIso S N).hom =
      (restrictLocalizeIso S M).hom ≫ g := by
  apply restrict_localize_hom_ext
  intro x
  -- Only the composition applications are unfolded: unfolding `Functor.comp_map` as well
  -- would destroy the `(res ⋙ locFun).map g` pattern the naturality lemma matches on.
  simp only [hom_comp, LinearMap.coe_comp, Function.comp_apply]
  rw [restrict_localize_map_counit,
    restrictLocalizeIso_hom_counit,
    restrictLocalizeIso_hom_counit,
    restrictScalars_algebraMap_map_hom_apply]

/-- **Stacks 07JY.** The category of `Localization S`-modules is equivalent to the full
subcategory of `R`-modules on which every `s ∈ S` acts invertibly. The functor is
`ModuleCat.localizedModuleFunctor` restricted to the subcategory; the quasi-inverse is
restriction of scalars along `algebraMap R (Localization S)`. -/
@[stacks 07JY]
noncomputable def equivalence [Small.{v, u} R] :
    Inverting S ≌ ModuleCat.{v} (Localization S) :=
  CategoryTheory.Equivalence.mk
    (localize S) (restrict S (Localization S))
    ((NatIso.ofComponents (localizeRestrictIso S)
      (localizeRestrictIso_naturality S)).symm)
    (NatIso.ofComponents (restrictLocalizeIso S)
      (restrictLocalizeIso_naturality S))

instance localize_isEquivalence [Small.{v, u} R] : (localize S).IsEquivalence :=
  (equivalence S).isEquivalence_functor

end ModuleCat.Localization

end
