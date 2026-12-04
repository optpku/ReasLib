/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.TensorProduct.Quotient
public import ReasLib.Algebra.Category.CommAlgCat.IndEtale.Presentation
public import ReasLib.RingTheory.RingHom.IndEtale.BaseChange

/-!
# Base change of stages in ind-étale presentations

For an ind-étale `R`-algebra `D` and an `R`-algebra `S`, this module defines the
diagram of presented étale factorizations into `S ⊗[R] D` over a universe lift of
`S`. It also tensors each stage of a supplied presentation of `D` with `S`
and proves that the resulting stage is étale over the lifted scalar ring.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TensorProduct

noncomputable section

universe v w u

namespace CommAlgCat.IndEtale

namespace BaseChangePresentation

variable (R : Type u) [CommRing R] (S : Type w) [CommRing S] [Algebra R S]
    (D : IndEtale.{v} R)

/-- The scalar lift required by the endpoint-sized ind-étale predicate. -/
abbrev Base := ULift.{max w v} S

/-- The actual tensor-product target. -/
abbrev Target := S ⊗[R] D

/-- The scalar action on the tensor target induced by the lifted base. -/
instance targetAlgebra : Algebra (Base.{v} S) (Target R S D) :=
  ((algebraMap S (Target R S D)).comp ULift.ringEquiv.toRingHom).toAlgebra

/-- The small category of all presented étale factorizations into the tensor target. -/
abbrev Index := FactorizationIndex (Base.{v} S) (Target R S D)

/-- The ring diagram of these factorizations. -/
def ringDiagram : Index R S D ⥤ CommRingCat.{max w v} :=
  diagram (Base.{v} S) (Target R S D) ⋙ forget₂ (CommAlgCat (Base.{v} S)) CommRingCat

variable (P : RawPresentation D)

/-- The scalar action on a tensor stage induced by the lifted scalar ring. -/
@[reducible]
def stageAlgebra (i : P.Index) : Algebra (Base.{v} S) (S ⊗[R] P.stage i) :=
  ((algebraMap S (S ⊗[R] P.stage i)).comp ULift.ringEquiv.toRingHom).toAlgebra

/-- Tensoring a bundled stage of the supplied presentation, with its lifted scalar action. -/
def Stage (i : P.Index) : CommAlgCat.{max w u v} (Base.{v} S) :=
  @CommAlgCat.of (Base.{v} S) _ (S ⊗[R] P.stage i) _ (stageAlgebra R S D P i)

/-- Every tensor stage is étale over the lifted scalar ring. -/
theorem stageEtale (i : P.Index) : Algebra.Etale (Base.{v} S) (Stage R S D P i) := by
  exact @Algebra.Etale.comp (Base.{v} S) S (Stage R S D P i) _ _
    ((ULift.ringEquiv : Base.{v} S ≃+* S).toRingHom.toAlgebra) _
    (stageAlgebra R S D P i) (inferInstance : Algebra S (S ⊗[R] P.stage i))
    (@IsScalarTower.of_algebraMap_eq (Base.{v} S) S (Stage R S D P i) _ _ _
      ((ULift.ringEquiv : Base.{v} S ≃+* S).toRingHom.toAlgebra)
      (inferInstance : Algebra S (S ⊗[R] P.stage i)) (stageAlgebra R S D P i)
      (fun _ ↦ rfl))
    (RingHom.Etale.of_bijective (f := (ULift.ringEquiv : Base.{v} S ≃+* S).toRingHom)
      ULift.ringEquiv.bijective).toAlgebra
    (@Algebra.Etale.baseChange R (P.stage i) S _ _ _ _ _ (P.stageEtale i))

end BaseChangePresentation

end CommAlgCat.IndEtale
