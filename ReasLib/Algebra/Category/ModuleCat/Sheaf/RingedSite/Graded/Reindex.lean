/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Algebra

/-!
# Reindexing graded algebra sheaves

An additive homomorphism of grading monoids pulls a graded algebra sheaf back to the source
grading monoid.  The unit and multiplication are transported along preservation of zero and
addition.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.GradedAlgebraSheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable {𝒪 : Sheaf J CommRingCat.{max u v}}
variable {ι κ : Type} [AddMonoid ι] [AddMonoid κ]

/-- The unit of a graded algebra sheaf transported to degree zero along an additive homomorphism. -/
noncomputable def reindexOne
    (𝒜 : GradedAlgebraSheaf 𝒪 κ) (φ : ι →+ κ) (U : Cᵒᵖ) :
    (𝒜 (φ 0)).val.obj U :=
  Eq.mp
    (congrArg (fun k : κ ↦ ((𝒜 k).val.obj U : Type (max u v))) φ.map_zero.symm)
    (𝒜.one U)

/-- The multiplication of a graded algebra sheaf transported along preservation of addition. -/
noncomputable def reindexMul
    (𝒜 : GradedAlgebraSheaf 𝒪 κ) (φ : ι →+ κ) (U : Cᵒᵖ) (n m : ι) :
    letI : CommRing ((Sheaf.ringSheafOfComm 𝒪).obj.obj U) :=
      inferInstanceAs (CommRing (𝒪.obj.obj U))
    (𝒜 (φ n)).val.obj U →ₗ[(Sheaf.ringSheafOfComm 𝒪).obj.obj U]
      (𝒜 (φ m)).val.obj U →ₗ[(Sheaf.ringSheafOfComm 𝒪).obj.obj U] (𝒜 (φ (n + m))).val.obj U :=
  letI : CommRing ((Sheaf.ringSheafOfComm 𝒪).obj.obj U) :=
    inferInstanceAs (CommRing (𝒪.obj.obj U))
  Eq.mp
    (congrArg
      (fun k : κ ↦
        (𝒜 (φ n)).val.obj U →ₗ[(Sheaf.ringSheafOfComm 𝒪).obj.obj U]
          (𝒜 (φ m)).val.obj U →ₗ[(Sheaf.ringSheafOfComm 𝒪).obj.obj U] (𝒜 k).val.obj U)
      (φ.map_add n m).symm)
    (𝒜.mul U (φ n) (φ m))

end SheafOfModules.RingedSite.GradedAlgebraSheaf
