/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.Noetherian.Defs

/-!
# The category of adically complete modules

The full subcategory of adically complete modules has ordinary kernels and
completed cokernels for finitely generated ideals, but need not be abelian.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace ModuleCat.AdicComplete

variable {R : Type u} [CommRing R] (I : Ideal R)

/-- The object property of `R`-modules that are `I`-adically complete. -/
abbrev property : ObjectProperty (ModuleCat.{v} R) :=
  fun M ↦ IsAdicComplete I M

/-- The full subcategory of `I`-adically complete `R`-modules. -/
abbrev category := (property I).FullSubcategory

/-- The inclusion of `I`-adically complete modules into all `R`-modules. -/
abbrev inclusion : category I ⥤ ModuleCat.{v} R := (property I).ι

/-- The underlying linear map of a morphism of `I`-adically complete modules. -/
abbrev linearMap {X Y : category I} (f : X ⟶ Y) :
    (inclusion I).obj X →ₗ[R] (inclusion I).obj Y :=
  ((inclusion I).map f).hom

/-- The ordinary cokernel of a morphism of `I`-adically complete modules. -/
abbrev ordinaryCokernel {X Y : category I} (f : X ⟶ Y) : ModuleCat.{v} R :=
  ModuleCat.of R ((inclusion I).obj Y ⧸ LinearMap.range (linearMap I f))

/-- The cokernel object in the category of `I`-adically complete modules, given by
the `I`-adic completion of the ordinary cokernel. -/
noncomputable def cokernelObj (hI : I.FG) {X Y : category I} (f : X ⟶ Y) :
    category I :=
  ⟨ModuleCat.of R (AdicCompletion I (ordinaryCokernel I f)),
    AdicCompletion.isAdicComplete hI⟩

/-- The canonical comparison from the ordinary cokernel to the completed cokernel. -/
noncomputable def cokernelComparison (hI : I.FG) {X Y : category I} (f : X ⟶ Y) :
    ordinaryCokernel I f ⟶ (inclusion I).obj (cokernelObj I hI f) :=
  ModuleCat.ofHom (AdicCompletion.of I (ordinaryCokernel I f))

end ModuleCat.AdicComplete
