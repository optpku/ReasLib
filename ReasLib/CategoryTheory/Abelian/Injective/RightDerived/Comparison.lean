/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

/-!
# One-way comparison for precomposition of right derived functors
-/

@[expose] public section

noncomputable section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Functor.RightDerived

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
variable {B : Type u₂} [Category.{v₂} B] [Abelian B]
variable {C : Type u₃} [Category.{v₃} C] [Abelian C]
variable (G : A ⥤ B) [G.Additive] [G.PreservesInjectiveObjects]
variable [HasInjectiveResolutions A] [HasInjectiveResolutions B]

/-- The augmentation mapped by an injective-preserving functor extends to degree zero
of an injective resolution of its image object. -/
def precompResolutionMapZero (X : A) :
    (injectiveResolution (G.obj X)).cocomplex.X 0 ⟶
      G.obj ((injectiveResolution X).cocomplex.X 0) :=
  -- Local instance justification (proof-local temporary data): needed only for this factorization.
  letI : Injective (G.obj ((injectiveResolution X).cocomplex.X 0)) :=
    G.injective_obj_of_injective ((injectiveResolution X).injective 0)
  @Injective.factorThru B _ (G.obj ((injectiveResolution X).cocomplex.X 0))
    (G.obj X) ((injectiveResolution (G.obj X)).cocomplex.X 0) inferInstance
    (G.map ((injectiveResolution X).ι.f 0)) ((injectiveResolution (G.obj X)).ι.f 0)
    (InjectiveResolution.instMonoFNatι (injectiveResolution (G.obj X)) 0)

variable (F : B ⥤ C) [F.Additive]

end CategoryTheory.Functor.RightDerived

end
