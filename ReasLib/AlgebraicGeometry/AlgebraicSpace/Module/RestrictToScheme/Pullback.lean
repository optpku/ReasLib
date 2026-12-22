/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import Mathlib.CategoryTheory.Sites.Continuous
public import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Pullback
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.Algebra.Category.Ring.Sheaf
public import ReasLib.CategoryTheory.Sites.Ringed.Map
public import ReasLib.Algebra.Category.Ring.Sheaf.Internal
public import ReasLib.CategoryTheory.Sites.Topos.ModuleAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorScalarExtension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SpacesAtlasCharts
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.BaseChange
public import ReasLib.CategoryTheory.Sites.LocallyBijective.Inverse
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.BaseChange

/-! Explicit restriction/pullback comparison using the actual direct-image unit. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.AlgebraicSpace
open Sheaf.InternalModule

noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules.RestrictToScheme

variable {S : Scheme.{u}}

/-- Select a preimage of a specified function, using the specified default when no
preimage exists. The choice evidence comes from the branch condition itself. -/
def preimageOr {A B : Type u} (fallback : A) (f : A → B) (y : B) : A :=
  @dite _ (∃ x, f x = y) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ fallback)

/-- A selected preimage maps to the prescribed section whenever it is in the image. -/
theorem preimageOr_spec {A B : Type u} (fallback : A) (f : A → B) (y : B)
    (h : ∃ x, f x = y) : f (preimageOr fallback f y) = y := by
  simp only [preimageOr, dif_pos h, h.choose_spec]

/-- For an injective map, selecting a preimage of its value recovers the original section. -/
theorem preimageOr_apply {A B : Type u} (fallback : A) (f : A → B)
    (hf : Function.Injective f) (x : A) : preimageOr fallback f (f x) = x :=
  hf (preimageOr_spec fallback f (f x) ⟨x, rfl⟩)

/-- For a surjective map, the specified preimage function is a right inverse. -/
theorem preimageOr_rightInverse {A B : Type u} (fallback : A) (f : A → B)
    (hf : Function.Surjective f) : Function.RightInverse (preimageOr fallback f) f :=
  fun y ↦ preimageOr_spec fallback f y (hf y)

end AlgebraicGeometry.AlgebraicSpace.Modules.RestrictToScheme
