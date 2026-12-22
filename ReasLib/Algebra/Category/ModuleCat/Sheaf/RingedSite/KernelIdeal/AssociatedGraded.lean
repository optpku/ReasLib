/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Commutative
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.KernelIdeal
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Sheafification.Tensor
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SheafificationMonoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import Mathlib.Algebra.Module.GradedModule
public import ReasLib.Algebra.DirectSum.NatToInt
public import ReasLib.RingTheory.Ideal.AssociatedGraded.StageClass
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction

/-!
# Associated graded algebra sheaves of kernel ideals

For a morphism of commutative ring sheaves on one site, this file forms the sectionwise
associated graded modules of its kernel ideal, extends scalars to the target ring sheaf, and
sheafifies.  The sectionwise unit and multiplication induce a commutative naturally graded
algebra sheaf.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal
open scoped TensorProduct

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite.KernelIdeal.AssociatedGraded

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {A O₂ : Sheaf J CommRingCat.{max u v}}

/-- The degree-`n` homogeneous section module of the associated graded ring of the
sectionwise kernel ideal. -/
abbrev gradeObj (pi : A ⟶ O₂) (n : ℕ) (U : Cᵒᵖ) :
    ModuleCat.{max u v} (A.obj.obj U) :=
  ModuleCat.of (A.obj.obj U)
    (Ideal.AssociatedGraded.grade (KernelIdeal.sectionIdeal pi U) n)

/-- The degree-`n` scalar extension of the sectionwise homogeneous grade to the target
section ring. -/
noncomputable abbrev obj (pi : A ⟶ O₂) (n : ℕ) (U : Cᵒᵖ) :
    ModuleCat.{max u v} (O₂.obj.obj U) :=
  (ModuleCat.extendScalars (pi.hom.app U).hom).obj (gradeObj pi n U)

/-- Naturality of the ring-sheaf morphism, expressed as equality of composite ring
homomorphisms. -/
theorem ringSquare (pi : A ⟶ O₂) {U V : Cᵒᵖ} (f : U ⟶ V) :
    (pi.hom.app V).hom.comp (A.obj.map f).hom =
      (O₂.obj.map f).hom.comp (pi.hom.app U).hom := by
  exact congrArg CommRingCat.Hom.hom (pi.hom.naturality f)

/-- The scalar extension of the successive quotient `I ^ n / I ^ (n + 1)` on an object of
the site. -/
noncomputable abbrev pieceObj (pi : A ⟶ O₂) (n : ℕ) (U : Cᵒᵖ) :
    ModuleCat.{max u v} (O₂.obj.obj U) :=
  (ModuleCat.extendScalars (pi.hom.app U).hom).obj
    (ModuleCat.of (A.obj.obj U)
      (Ideal.AssociatedGraded.piece (KernelIdeal.sectionIdeal pi U) (A.obj.obj U) n))

/-- Bilinear multiplication between two homogeneous grades of an associated graded ring. -/
noncomputable def gradeMulLinear
    {R : Type w} [CommRing R] (I : Ideal R) (n m : ℕ) :
    Ideal.AssociatedGraded.grade I n →ₗ[R]
      Ideal.AssociatedGraded.grade I m →ₗ[R]
        Ideal.AssociatedGraded.grade I (n + m) where
  toFun x :=
    { toFun := fun y ↦ ⟨(x : Ideal.AssociatedGraded.ring I) * y,
          SetLike.mul_mem_graded x.2 y.2⟩
      map_add' := by
        intro y z
        ext
        exact mul_add _ _ _
      map_smul' := by
        intro r y
        apply Subtype.ext
        change (x : Ideal.AssociatedGraded.ring I) *
            (r • (y : Ideal.AssociatedGraded.ring I)) =
          r •
            ((x : Ideal.AssociatedGraded.ring I) *
            (y : Ideal.AssociatedGraded.ring I))
        exact Algebra.mul_smul_comm r _ _ }
  map_add' x y := LinearMap.ext fun z ↦ Subtype.ext <| by
    change ((x : Ideal.AssociatedGraded.ring I) +
        (y : Ideal.AssociatedGraded.ring I)) *
        (z : Ideal.AssociatedGraded.ring I) =
      (x : Ideal.AssociatedGraded.ring I) *
          (z : Ideal.AssociatedGraded.ring I) +
        (y : Ideal.AssociatedGraded.ring I) *
          (z : Ideal.AssociatedGraded.ring I)
    exact add_mul _ _ _
  map_smul' r x := LinearMap.ext fun y ↦ Subtype.ext <| by
    change (r • (x : Ideal.AssociatedGraded.ring I)) *
          (y : Ideal.AssociatedGraded.ring I) =
      r •
        ((x : Ideal.AssociatedGraded.ring I) *
        (y : Ideal.AssociatedGraded.ring I))
    exact Algebra.smul_mul_assoc r _ _

/-- Multiplication of homogeneous grades as a morphism out of their tensor product. -/
noncomputable def gradeMulHom
    {R : Type w} [CommRing R] (I : Ideal R) (n m : ℕ) :
    tensorObj
        (ModuleCat.of R (Ideal.AssociatedGraded.grade I n))
        (ModuleCat.of R (Ideal.AssociatedGraded.grade I m)) ⟶
      ModuleCat.of R (Ideal.AssociatedGraded.grade I (n + m)) :=
  ModuleCat.ofHom (TensorProduct.lift (gradeMulLinear I n m))

/-- The scalar-ring map into the degree-zero homogeneous grade. -/
noncomputable def gradeOneLinear
    {R : Type w} [CommRing R] (I : Ideal R) :
    R →ₗ[R] Ideal.AssociatedGraded.grade I 0 where
  toFun r := r •
    (⟨1, SetLike.one_mem_graded (Ideal.AssociatedGraded.grade I)⟩ :
      Ideal.AssociatedGraded.grade I 0)
  map_add' r s := by rw [add_smul]
  map_smul' r s := by
    change (r * s) •
        (⟨1, SetLike.one_mem_graded (Ideal.AssociatedGraded.grade I)⟩ :
          Ideal.AssociatedGraded.grade I 0) =
      r • s •
        (⟨1, SetLike.one_mem_graded (Ideal.AssociatedGraded.grade I)⟩ :
          Ideal.AssociatedGraded.grade I 0)
    exact mul_smul r s _

/-- The scalar-ring map into degree zero as a morphism of modules. -/
noncomputable def gradeOneHom
    {R : Type w} [CommRing R] (I : Ideal R) :
    𝟙_ (ModuleCat.{w} R) ⟶
      ModuleCat.of R (Ideal.AssociatedGraded.grade I 0) :=
  ModuleCat.ofHom (gradeOneLinear I)

/-- Objectwise multiplication after extending homogeneous grades to the target section ring. -/
noncomputable def mulObj (pi : A ⟶ O₂) (U : Cᵒᵖ) (n m : ℕ) :
    tensorObj (obj pi n U) (obj pi m U) ⟶ obj pi (n + m) U :=
  μ (ModuleCat.extendScalars (pi.hom.app U).hom)
      (gradeObj pi n U) (gradeObj pi m U) ≫
    (ModuleCat.extendScalars (pi.hom.app U).hom).map
      (gradeMulHom (KernelIdeal.sectionIdeal pi U) n m)

/-- Objectwise degree-zero unit after extending the homogeneous grade to the target section
ring. -/
noncomputable def oneObj (pi : A ⟶ O₂) (U : Cᵒᵖ) :
    𝟙_ (ModuleCat.{max u v} (O₂.obj.obj U)) ⟶ obj pi 0 U :=
  ε (ModuleCat.extendScalars (pi.hom.app U).hom) ≫
    (ModuleCat.extendScalars (pi.hom.app U).hom).map
      (gradeOneHom (KernelIdeal.sectionIdeal pi U))

end SheafOfModules.RingedSite.KernelIdeal.AssociatedGraded
