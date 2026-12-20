/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteLocallyConstant.Forward
public import Mathlib.Algebra.Module.Shrink
public import Mathlib.Data.Fintype.Shrink
public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
public import Mathlib.CategoryTheory.Limits.MorphismProperty
public import Mathlib.CategoryTheory.Limits.Types.Products
public import Mathlib.CategoryTheory.Limits.Yoneda

/-!
# Module sheaves from finite continuous representations

The underlying finite locally constant sheaf comes from the set-level Galois
equivalence. Module operations are transported as equivariant maps and evaluated
sectionwise. No inverse of the module-valued forward equivalence is used.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Action.ModuleCat Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped FintypeCatDiscrete

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme.ModuleSheafInverse

variable (Λ : Type v) [Ring Λ]
variable {X : Scheme.{u}} [ConnectedSpace X]
variable (xbar : GeometricPoint X)

variable [HasWeakSheafify X.smallEtaleTopology (Type (u + 1))]
variable [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (Type (u + 1))]

/-- Forgetting finite étaleness preserves the native finite limits over the base. -/
instance finiteEtaleToEtale_preservesFiniteLimits :
    PreservesFiniteLimits (finiteEtaleToEtaleFunctor (X := X)) := by
  letI : MorphismProperty.HasOfPostcompProperty
      finiteEtaleMorphism finiteEtaleMorphism :=
    { of_postcomp := by
        intro Y Z W f g hg hfg
        letI : IsFinite g := hg.1
        letI : IsFinite (f ≫ g) := hfg.1
        exact ⟨IsFinite.of_comp f g,
          MorphismProperty.of_postcomp (W := @Etale) f g hg.2 hfg.2⟩ }
  letI : finiteEtaleMorphism.ContainsIdentities :=
    ⟨fun Y => ⟨MorphismProperty.id_mem (@IsFinite) Y,
      (inferInstance : Etale (𝟙 Y))⟩⟩
  letI : finiteEtaleMorphism.IsStableUnderComposition :=
    { comp_mem := by
        intro Y Z W f g hf hg
        exact ⟨MorphismProperty.comp_mem (@IsFinite) f g hf.1 hg.1,
          @Etale.etale_comp _ _ f _ g hf.2 hg.2⟩ }
  letI : finiteEtaleMorphism.IsStableUnderBaseChange :=
    MorphismProperty.IsStableUnderBaseChange.inf (P := @IsFinite) (Q := @Etale)
  let F := finiteEtaleToEtaleFunctor (X := X)
  let G := Scheme.Etale.forget X
  letI : PreservesFiniteLimits (F ⋙ G) := by
    let forgetToOver := MorphismProperty.Over.forget finiteEtaleMorphism ⊤ X
    change PreservesFiniteLimits forgetToOver
    letI : PreservesLimit (Functor.empty.{0} (FiniteEtale X)) forgetToOver := by
      apply preservesLimit_of_preserves_limit_cone
        (MorphismProperty.Over.mkIdTerminal finiteEtaleMorphism X)
      exact (isLimitMapConeEmptyConeEquiv forgetToOver _).symm
        CategoryTheory.Over.mkIdTerminal
    letI : PreservesLimitsOfShape (Discrete PEmpty.{1}) forgetToOver :=
      preservesLimitsOfShape_pempty_of_preservesTerminal forgetToOver
    letI : CreatesLimitsOfShape WalkingCospan forgetToOver :=
      MorphismProperty.Over.createsLimitsOfShape_walkingCospan finiteEtaleMorphism X
    letI : PreservesLimitsOfShape WalkingCospan forgetToOver :=
      preservesLimitOfShape_of_createsLimitsOfShape_and_hasLimitsOfShape forgetToOver
    exact preservesFiniteLimits_of_preservesTerminal_and_pullbacks forgetToOver
  letI : ReflectsLimitsOfSize.{0, 0} G := fullyFaithful_reflectsLimits G
  exact preservesFiniteLimits_of_reflects_of_preserves F G

variable [Finite Λ]

end AlgebraicGeometry.Scheme.ModuleSheafInverse
