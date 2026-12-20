/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.FlatOver
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections

/-!
# Open-cover criteria for flat scheme modules

This leaf records the sectionwise and open-local forms of relative flatness of
quasi-coherent scheme modules.  The cover structures retain their chosen opens,
so they can be constructed once and then reused by localization arguments.
-/

@[expose] public section

open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u v w

namespace AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}}

/-- The `f⁻¹𝒪_S`-module obtained from `ℱ : X.Modules` by restriction of scalars along `f`. -/
abbrev relativeModuleOver
    (ℱ : X.Modules) (f : X ⟶ S) :=
  SheafOfModules.relativeModule ℱ f.toShHom

/-- Flatness of sections of `ℱ` over a compatible affine-open pair `U ⊆ f⁻¹(V)`. -/
@[stacks 01U4 "flatness of sections on a compatible open pair"]
abbrev flatOnAffineOpenPair
    (ℱ : X.Modules) (f : X ⟶ S)
    (U : X.Opens) (V : S.Opens) (e : U ≤ f ⁻¹ᵁ V) : Prop :=
  Module.Flat Γ(S, V) (Scheme.Hom.sectionsMod f V U e ℱ)

/-- Sectionwise flatness of `ℱ` over every compatible affine-open pair over `S`. -/
@[stacks 01U4 "affine-open sectionwise flatness"]
abbrev affineOpenSectionsFlatOver
    (ℱ : X.Modules) (f : X ⟶ S) : Prop :=
  ∀ ⦃U : X.Opens⦄, IsAffineOpen U →
    ∀ ⦃V : S.Opens⦄, IsAffineOpen V → ∀ e : U ≤ f ⁻¹ᵁ V,
      flatOnAffineOpenPair ℱ f U V e

/-- Affine-open-cover data witnessing flatness of a module over a scheme morphism. -/
structure FlatAffineOpenCover
    (ℱ : X.Modules) (f : X ⟶ S) where
  /-- The indexing type for target affine opens. -/
  J : Type v
  /-- The target affine open cover. -/
  V : J → S.Opens
  /-- The target affine opens cover `S`. -/
  iSup_eq_top : (⨆ j, V j) = ⊤
  /-- Every target member is affine. -/
  affine_V : ∀ j, IsAffineOpen (V j)
  /-- The indexing type for source affine opens over each target open. -/
  I : J → Type w
  /-- The source affine open cover over each target open. -/
  U : ∀ j, I j → X.Opens
  /-- The source opens cover the inverse image of the corresponding target open. -/
  iSup_eq_preimage : ∀ j, (⨆ i, U j i) = f ⁻¹ᵁ V j
  /-- Every source member is affine. -/
  affine_U : ∀ j i, IsAffineOpen (U j i)
  /-- Sections on every affine-open pair are flat over the target section ring. -/
  appLE_flat :
    ∀ j i, ∃ e : U j i ≤ f ⁻¹ᵁ V j, flatOnAffineOpenPair ℱ f (U j i) (V j) e

end AlgebraicGeometry.Scheme.Modules
