/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Shifted Morphisms Across Derived T-Structure Bounds

The generic t-structure orthogonality theorem gives vanishing below the gap
between two bounds. At the boundary, the canonical homology map identifies a
shifted morphism with a morphism between the two extremal homology objects.
-/

noncomputable section

universe w v u

open CategoryTheory
open CategoryTheory.Pretriangulated

variable {A : Type u} [Category.{v} A] [Abelian A]
  [HasDerivedCategory.{w} A]

namespace DerivedCategory.ShiftedHom

namespace Boundary

/-- The canonical map from a boundary-degree shifted morphism to the induced
morphism between extremal homology objects. -/
@[stacks 06XS]
noncomputable def toHomology (X Y : DerivedCategory A) (a b : ℤ) :
    CategoryTheory.ShiftedHom X Y (b - a) →
      ((homologyFunctor A a).obj X ⟶ (homologyFunctor A b).obj Y) :=
  fun f ↦ (homologyFunctor A 0).shiftMap f a b (sub_add_cancel b a)

/-- The native representative of an object with an upper bound has that cohomology bound. -/
theorem representative_isLE (X : DerivedCategory A) (a : ℤ) (hX : X.IsLE a) :
    (Q.objPreimage X).IsLE a := by
  letI := hX
  letI : (Q.obj (Q.objPreimage X)).IsLE a :=
    TStructure.t.isLE_of_iso (Q.objObjPreimageIso X).symm a
  exact (isLE_Q_obj_iff _ _).mp inferInstance

/-- The native representative of an object with a lower bound has that cohomology bound. -/
theorem representative_isGE (Y : DerivedCategory A) (b : ℤ) (hY : Y.IsGE b) :
    (Q.objPreimage Y).IsGE b := by
  letI := hY
  letI : (Q.obj (Q.objPreimage Y)).IsGE b :=
    TStructure.t.isGE_of_iso (Q.objObjPreimageIso Y).symm b
  exact (isGE_Q_obj_iff _ _).mp inferInstance

/-- Homology of the given derived object identified with homology of its native
localization representative. Both maps are the existing realization comparisons. -/
noncomputable def representativeHomologyIso (X : DerivedCategory A) (a : ℤ) :
    (homologyFunctor A a).obj X ≅ (Q.objPreimage X).homology a :=
  (homologyFunctor A a).mapIso (Q.objObjPreimageIso X).symm ≪≫
    (homologyFunctorFactors A a).app (Q.objPreimage X)

/-- Formal localization of the native upper-truncation quasi-isomorphism. Its certificate
is Mathlib's proved truncation criterion applied to the supplied upper bound. -/
noncomputable def upperTruncationIso (X : DerivedCategory A) (a : ℤ) (hX : X.IsLE a) :
    Q.obj ((Q.objPreimage X).truncLE a) ≅ Q.obj (Q.objPreimage X) := by
  letI := representative_isLE X a hX
  exact asIso (Q.map ((Q.objPreimage X).ιTruncLE a))

/-- Formal localization of the native lower-truncation quasi-isomorphism, using only
Mathlib's proved criterion and the supplied lower bound. -/
noncomputable def lowerTruncationIso (Y : DerivedCategory A) (b : ℤ) (hY : Y.IsGE b) :
    Q.obj (Q.objPreimage Y) ≅ Q.obj ((Q.objPreimage Y).truncGE b) := by
  letI := representative_isGE Y b hY
  exact asIso (Q.map ((Q.objPreimage Y).πTruncGE b))

end Boundary

end DerivedCategory.ShiftedHom

namespace DerivedCategory.Single.ShiftedHom

/-- Shifted morphisms of degree zero between single-degree derived objects
are canonically equivalent to morphisms in the abelian category. -/
@[stacks 06XS]
noncomputable def zeroEquiv (B A' : A) :
    CategoryTheory.ShiftedHom
        ((singleFunctor A 0).obj B) ((singleFunctor A 0).obj A') (0 : ℤ) ≃ (B ⟶ A') :=
  (CategoryTheory.ShiftedHom.homEquiv
      (X := (singleFunctor A 0).obj B)
      (Y := (singleFunctor A 0).obj A') (0 : ℤ) rfl).symm |>.trans
    ((Functor.FullyFaithful.ofFullyFaithful (singleFunctor A 0)).homEquiv
      (X := B) (Y := A')).symm

end DerivedCategory.Single.ShiftedHom
