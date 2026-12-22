/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.HomotopyCategory.QuasiIso.Bounded
public import ReasLib.CategoryTheory.ObjectProperty.Localization.Triangulated.VerdierQuotient.Kernel
public import ReasLib.CategoryTheory.DerivedCategory.Bounded
public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import Mathlib.CategoryTheory.Localization.Triangulated
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Localization of Bounded Homotopy Categories

@stack 0159
@stack 05RW

This module owns the canonical functors from `K⁺(A)`, `K⁻(A)`, and `Kᵇ(A)` to the corresponding
bounded derived categories. It computes their kernels and registers the localization structures.
The denominator and acyclic object properties themselves live one layer lower in
`HomotopyCategory.QuasiIso.Bounded`.
-/

open CategoryTheory.Limits CategoryTheory.MorphismProperty CategoryTheory.ObjectProperty
open ComplexShape DerivedCategory.TStructure
open scoped CategoryTheory

noncomputable section

universe w v u

namespace CategoryTheory

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] [HasDerivedCategory.{w} 𝒜]

namespace DerivedCategory.Plus

/-- After inclusion into the ambient derived category, the bounded-below
localization agrees with the ordinary derived localization of the underlying complex. -/
@[stacks 0159]
noncomputable def Qh.compInclusionIso (𝒜 : Type u) [Category.{v} 𝒜] [Abelian 𝒜]
    [HasDerivedCategory.{w} 𝒜] :
    ((DerivedCategory.Plus.Q : CochainComplex.Plus 𝒜 ⥤ DerivedCategory.Plus 𝒜) ⋙
      (DerivedCategory.Plus.ι : DerivedCategory.Plus 𝒜 ⥤ DerivedCategory 𝒜)) ≅
      CochainComplex.Plus.ι 𝒜 ⋙
        (DerivedCategory.Q : CochainComplex 𝒜 ℤ ⥤ DerivedCategory 𝒜) :=
  Functor.associator
      (HomotopyCategory.Plus.quotient 𝒜)
      (DerivedCategory.Plus.Qh : HomotopyCategory.Plus 𝒜 ⥤ DerivedCategory.Plus 𝒜)
      (DerivedCategory.Plus.ι : DerivedCategory.Plus 𝒜 ⥤ DerivedCategory 𝒜) ≪≫
    Functor.isoWhiskerLeft
      (HomotopyCategory.Plus.quotient 𝒜)
      (DerivedCategory.Plus.QhCompιIsoιCompQh 𝒜) ≪≫
    Functor.associator
      (HomotopyCategory.Plus.quotient 𝒜)
      (HomotopyCategory.Plus.ι 𝒜)
      DerivedCategory.Qh ≪≫
    Functor.isoWhiskerRight
      (HomotopyCategory.Plus.quotientCompιIso 𝒜)
      DerivedCategory.Qh ≪≫
    Functor.isoWhiskerLeft
      (CochainComplex.Plus.ι 𝒜)
      (DerivedCategory.quotientCompQhIso 𝒜)

end DerivedCategory.Plus

namespace DerivedCategory.Minus

/-- The ambient localization sends bounded-above homotopy objects to bounded-above derived
objects. -/
theorem Qh.object_mem (X : HomotopyCategory.Minus 𝒜) :
    (t.minus : ObjectProperty (DerivedCategory 𝒜)) (DerivedCategory.Qh.obj X.obj) := by
  obtain ⟨bound, boundInstance⟩ := X.property
  exact ⟨bound, t.isLE_of_iso
    ((DerivedCategory.quotientCompQhIso 𝒜).symm.app X.obj.as) bound⟩

/-- A chosen cochain representative of a bounded-above derived object has vanishing homology in
sufficiently positive degrees. -/
theorem Representative.homology_eventually_zero (X : DerivedCategory.Minus 𝒜) :
    ∃ b : ℤ, ∀ i : ℤ, b < i →
      IsZero ((DerivedCategory.Q.objPreimage X.obj).homology i) := by
  obtain ⟨bound, boundInstance⟩ := X.property
  have representativeBound :
      (DerivedCategory.Q.obj (DerivedCategory.Q.objPreimage X.obj)).IsLE bound :=
    t.isLE_of_iso (DerivedCategory.Q.objObjPreimageIso X.obj).symm bound
  have complexBound := (DerivedCategory.isLE_Q_obj_iff _ bound).mp representativeBound
  refine ⟨bound, fun degree inequality => ?_⟩
  exact ((DerivedCategory.Q.objPreimage X.obj).exactAt_of_isLE
    bound degree inequality).isZero_homology

/-- The canonical localization functor `K⁻(A) ⥤ D⁻(A)`. -/
@[stacks 05RW "bounded-above derived localization functor"]
noncomputable def Qh (𝒜 : Type u) [Category.{v} 𝒜] [Abelian 𝒜]
    [HasDerivedCategory.{w} 𝒜] :
    HomotopyCategory.Minus 𝒜 ⥤ DerivedCategory.Minus 𝒜 :=
  (t.minus : ObjectProperty (DerivedCategory 𝒜)).lift
    ((HomotopyCategory.minus 𝒜).ι ⋙ DerivedCategory.Qh) Qh.object_mem

/-- Composing `Qh` with the bounded-above inclusion recovers the ambient localization. -/
noncomputable def Qh.compInclusionIso (𝒜 : Type u) [Category.{v} 𝒜] [Abelian 𝒜]
    [HasDerivedCategory.{w} 𝒜] :
    Qh 𝒜 ⋙ DerivedCategory.Minus.ι ≅
      (HomotopyCategory.minus 𝒜).ι ⋙ DerivedCategory.Qh :=
  Iso.refl _

/-- Every bounded-above derived object is represented by a bounded-above homotopy object. -/
theorem Qh.essSurj : (Qh 𝒜).EssSurj where
  mem_essImage := by
    rintro ⟨object, bound, complex, comparison, complexBound⟩
    refine ⟨⟨(HomotopyCategory.quotient 𝒜 (up ℤ)).obj complex,
      ⟨bound, complexBound⟩⟩, ⟨?_⟩⟩
    exact DerivedCategory.Minus.ι.preimageIso
      ((DerivedCategory.quotientCompQhIso 𝒜).app complex ≪≫ comparison.symm)

end DerivedCategory.Minus

namespace DerivedCategory.Bounded

end DerivedCategory.Bounded

end CategoryTheory
