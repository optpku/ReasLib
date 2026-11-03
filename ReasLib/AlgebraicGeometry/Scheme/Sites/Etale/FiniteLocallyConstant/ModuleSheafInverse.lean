/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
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
    PreservesFiniteLimits (finiteEtaleToEtaleFunctor (X := X)) where
  preservesFiniteLimits J _ _ := by
    letI : MorphismProperty.HasOfPostcompProperty
        finiteEtaleMorphism finiteEtaleMorphism :=
      { of_postcomp := by
          intro Y Z W f g hg hfg
          letI : IsFinite g := hg.1
          letI : IsFinite (f ≫ g) := hfg.1
          exact ⟨IsFinite.of_comp f g,
            MorphismProperty.of_postcomp (W := @Etale) f g hg.2 hfg.2⟩ }
    let F := finiteEtaleToEtaleFunctor (X := X)
    let G := MorphismProperty.Over.forget (@Etale) ⊤ X
    let p : PreservesLimitsOfShape J (F ⋙ G) :=
      inferInstanceAs (PreservesLimitsOfShape J
        (MorphismProperty.Over.forget finiteEtaleMorphism ⊤ X))
    let r : ReflectsLimitsOfShape J G :=
      (fullyFaithful_reflectsLimits G).reflectsLimitsOfShape (J := J)
    exact @preservesLimitsOfShape_of_reflects_of_preserves
      _ _ _ _ J _ _ _ F G p r

variable [Finite Λ]

end AlgebraicGeometry.Scheme.ModuleSheafInverse
