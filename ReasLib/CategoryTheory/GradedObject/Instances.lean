/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/CategoryTheory/GradedObject/Abelian.lean
-/

module

public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.Transfer
public import Mathlib.Algebra.Module.Pi
public import Mathlib.CategoryTheory.GradedObject
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Instances for graded objects

Limits and colimits are constructed from the corresponding limits and colimits in each degree.
Addition and scalar multiplication are pointwise. The equivalence with `Discrete β ⥤ C`
transfers the abelian structure.
-/

@[expose] public section

open CategoryTheory Category Limits
open scoped CategoryTheory

universe w v' u' v u w'

namespace CategoryTheory

/-- The conventional notation `Gr(C)` for the category of integer-graded objects in `C`. -/
scoped notation "Gr(" C ")" => GradedObject ℤ C

namespace GradedObject

variable {β : Type w} {C : Type u} [Category.{v} C]

/-- Graded objects inherit their preadditive structure pointwise.  Its induced zero morphisms
agree definitionally with the canonical pointwise zero morphisms of `GradedObject`. -/
@[stacks 0126 "the preadditive structure, for an arbitrary index type"]
noncomputable instance preadditive [Preadditive C] : Preadditive (GradedObject β C) where
  homGroup := fun X Y ↦
    inferInstanceAs (AddCommGroup (∀ b : β, X b ⟶ Y b))
  add_comp _ _ _ f f' g := by
    funext p
    exact Preadditive.add_comp _ _ _ (f p) (f' p) (g p)
  comp_add _ _ _ f g g' := by
    funext p
    exact Preadditive.comp_add _ _ _ (f p) (g p) (g' p)

/-- Graded objects inherit an `R`-linear structure componentwise. -/
noncomputable instance linear {R : Type w'} [Semiring R] [Preadditive C] [Linear R C] :
    Linear R (GradedObject β C) where
  homModule X Y := inferInstanceAs (Module R (∀ b : β, X b ⟶ Y b))
  smul_comp _ _ _ r f g := by
    funext p
    exact Linear.smul_comp _ _ _ r (f p) (g p)
  comp_smul _ _ _ f r g := by
    funext p
    exact Linear.comp_smul _ _ _ (f p) r (g p)

section Limits

variable {J : Type u'} [Category.{v'} J] (F : J ⥤ GradedObject β C)

/-- A cone of graded objects is limit if it is so in each degree. -/
def isLimitOfEval (s : Cone F) (hs : ∀ b, IsLimit ((eval b).mapCone s)) : IsLimit s where
  lift t b := (hs b).lift ((eval b).mapCone t)
  fac t j := funext fun b => (hs b).fac ((eval b).mapCone t) j
  uniq t m hm := funext fun b => (hs b).uniq ((eval b).mapCone t) (m b) fun j => congr($(hm j) b)

variable [∀ b, HasLimit (F ⋙ eval b)]

/-- A cone for a functor `F : J ⥤ GradedObject β C` given in each degree `b` by the limit
of `F ⋙ eval b`. -/
@[simps]
noncomputable def coneOfHasLimitEval : Cone F where
  pt b := limit (F ⋙ eval b)
  π :=
    { app := fun j b => limit.π (F ⋙ eval b) j
      naturality := fun _ _ φ => funext fun b => (id_comp _).trans (limit.w (F ⋙ eval b) φ).symm }

/-- The cone `coneOfHasLimitEval F` is limit. -/
noncomputable def isLimitConeOfHasLimitEval : IsLimit (coneOfHasLimitEval F) :=
  isLimitOfEval _ _ (fun _ => limit.isLimit _)

instance : HasLimit F := ⟨⟨⟨_, isLimitConeOfHasLimitEval F⟩⟩⟩

instance (b : β) : PreservesLimit F (eval b) :=
  preservesLimit_of_preserves_limit_cone (isLimitConeOfHasLimitEval F) (limit.isLimit _)

end Limits

section Colimits

variable {J : Type u'} [Category.{v'} J] (F : J ⥤ GradedObject β C)

/-- A cocone of graded objects is colimit if it is so in each degree. -/
def isColimitOfEval (s : Cocone F) (hs : ∀ b, IsColimit ((eval b).mapCocone s)) : IsColimit s where
  desc t b := (hs b).desc ((eval b).mapCocone t)
  fac t j := funext fun b => (hs b).fac ((eval b).mapCocone t) j
  uniq t m hm := funext fun b => (hs b).uniq ((eval b).mapCocone t) (m b) fun j => congr($(hm j) b)

variable [∀ b, HasColimit (F ⋙ eval b)]

/-- A cocone for a functor `F : J ⥤ GradedObject β C` given in each degree `b` by the colimit
of `F ⋙ eval b`. -/
@[simps]
noncomputable def coconeOfHasColimitEval : Cocone F where
  pt b := colimit (F ⋙ eval b)
  ι :=
    { app := fun j b => colimit.ι (F ⋙ eval b) j
      naturality := fun _ _ φ => funext fun b => (colimit.w (F ⋙ eval b) φ).trans (comp_id _).symm }

/-- The cocone `coconeOfHasColimitEval F` is colimit. -/
noncomputable def isColimitCoconeOfHasColimitEval : IsColimit (coconeOfHasColimitEval F) :=
  isColimitOfEval _ _ (fun _ => colimit.isColimit _)

instance : HasColimit F := ⟨⟨⟨_, isColimitCoconeOfHasColimitEval F⟩⟩⟩

instance (b : β) : PreservesColimit F (eval b) := preservesColimit_of_preserves_colimit_cocone
  (isColimitCoconeOfHasColimitEval F) (colimit.isColimit _)

end Colimits

section Shapes

variable {J : Type u'} [Category* J]

instance hasLimitsOfShape [HasLimitsOfShape J C] : HasLimitsOfShape J (GradedObject β C) :=
  ⟨inferInstance⟩
instance hasColimitsOfShape [HasColimitsOfShape J C] : HasColimitsOfShape J (GradedObject β C) :=
  ⟨inferInstance⟩
instance hasFiniteLimits [HasFiniteLimits C] : HasFiniteLimits (GradedObject β C) :=
  ⟨fun _ => inferInstance⟩
instance hasFiniteColimits [HasFiniteColimits C] : HasFiniteColimits (GradedObject β C) :=
  ⟨fun _ => inferInstance⟩

/-- Finite products require only the corresponding products in the ambient category. -/
instance hasFiniteProducts [HasFiniteProducts C] : HasFiniteProducts (GradedObject β C) :=
  ⟨fun _ => inferInstance⟩

/-- Finite coproducts require only the corresponding coproducts in the ambient category. -/
instance hasFiniteCoproducts [HasFiniteCoproducts C] : HasFiniteCoproducts (GradedObject β C) :=
  ⟨fun _ => inferInstance⟩

variable (b : β)

instance [HasLimitsOfShape J C] : PreservesLimitsOfShape J (eval (C := C) b) := ⟨inferInstance⟩
instance [HasColimitsOfShape J C] : PreservesColimitsOfShape J (eval (C := C) b) :=
  ⟨inferInstance⟩
instance evalPreservesFiniteLimits [HasFiniteLimits C] : PreservesFiniteLimits (eval (C := C) b) :=
  ⟨fun _ => inferInstance⟩
instance evalPreservesFiniteColimits [HasFiniteColimits C] :
    PreservesFiniteColimits (eval (C := C) b) :=
  ⟨fun _ => inferInstance⟩

instance [HasFiniteLimits C] {X Y : GradedObject β C} (f : X ⟶ Y) [Mono f] (b : β) :
    Mono (f b) := inferInstanceAs (Mono ((eval b).map f))

instance [HasFiniteColimits C] {X Y : GradedObject β C} (f : X ⟶ Y) [Epi f] (b : β) :
    Epi (f b) := inferInstanceAs (Epi ((eval b).map f))

/-- A morphism of graded objects which is a monomorphism in each degree is a monomorphism. -/
lemma mono_of_mono_apply {X Y : GradedObject β C} (f : X ⟶ Y) (hf : ∀ b, Mono (f b)) : Mono f where
  right_cancellation g h eq := funext fun b => (hf b).right_cancellation (g b) (h b) congr($eq b)

/-- A morphism of graded objects which is an epimorphism in each degree is an epimorphism. -/
lemma epi_of_epi_apply {X Y : GradedObject β C} (f : X ⟶ Y) (hf : ∀ b, Epi (f b)) : Epi f where
  left_cancellation g h eq := funext fun b => (hf b).left_cancellation (g b) (h b) congr($eq b)

/-- A morphism of graded objects is a monomorphism iff it is so in each degree. -/
lemma mono_iff_mono_apply [HasFiniteLimits C] {X Y : GradedObject β C} (f : X ⟶ Y) :
    Mono f ↔ ∀ b, Mono (f b) := ⟨fun _ _ => inferInstance, mono_of_mono_apply f⟩

/-- A morphism of graded objects is an epimorphism iff it is so in each degree. -/
lemma epi_iff_epi_apply [HasFiniteColimits C] {X Y : GradedObject β C} (f : X ⟶ Y) :
    Epi f ↔ ∀ b, Epi (f b) := ⟨fun _ _ => inferInstance, epi_of_epi_apply f⟩

end Shapes

/-- Evaluation at a degree is additive. -/
instance evalAdditive [Preadditive C] (p : β) : (eval p : GradedObject β C ⥤ C).Additive where
  map_add := rfl

/-- Evaluation at a degree preserves zero morphisms. -/
instance evalPreservesZeroMorphisms [HasZeroMorphisms C] (p : β) :
    (eval p : GradedObject β C ⥤ C).PreservesZeroMorphisms where
  map_zero _ _ := rfl

/-- Evaluation at a degree is linear for the componentwise linear structure. -/
instance evalLinear {R : Type w'} [Semiring R] [Preadditive C] [Linear R C] (p : β) :
    Functor.Linear R (eval p : GradedObject β C ⥤ C) where
  map_smul _ _ := rfl

/-- Graded objects in an abelian category form an abelian category. -/
@[stacks 0126 "for an arbitrary index type"]
noncomputable instance abelian [Abelian C] : Abelian (GradedObject β C) :=
  abelianOfEquivalence (piEquivalenceFunctorDiscrete β C).functor

end GradedObject

end CategoryTheory
