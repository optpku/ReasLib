/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.ProjectiveCohomology
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Etale
open AlgebraicGeometry.SchemeOverField CategoryTheory.Action.ModuleCat
open CategoryTheory.ObjectProperty
open scoped AlgebraicGeometry

universe u

section

variable {k : Type u} [Field k]
variable (X : SchemeOverField k)
variable [Curve X] [Smooth X.hom] [GeometricallyConnected X.hom]
variable [ConnectedSpace X.left] [ConnectedSpace (geometricBaseChange X)]
variable {Λ : Type (u + 1)} [Ring Λ] [Finite Λ]
variable (ηbar : GeometricPoint (geometricBaseChange X))
variable [HasWeakSheafify X.left.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
variable [∀ U : X.left.Etale,
    HasWeakSheafify ((X.left.smallEtaleTopology).over U) (ModuleCat.{u + 1} Λ)]
variable [HasWeakSheafify (geometricBaseChange X).smallEtaleTopology (ModuleCat.{u + 1} Λ)]
variable [∀ P : X.left.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} Λ,
    (smallEtalePullback (geometricToArithmeticHom X)).op.HasLeftKanExtension P]
variable [(X.left.smallEtaleTopology).HasSheafCompose
    (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})]

section

/- Remark 64.29.2. On a projective curve, geometric H⁰ is naturally identified
with geometric fundamental-group invariants. -/

end

variable [ConnectedSpace (Spec (CommRingCat.of k))]
variable [CompactSpace X.left] [QuasiSeparatedSpace X.left]
variable (P : Compactification.Of (Spec (CommRingCat.of k)) X)
variable [Etale (Compactification.Of.ι P)]

variable [HasWeakSheafify P.obj.right.left.smallEtaleTopology
    (ModuleCat.{u + 1} Λ)]
variable [HasWeakSheafify
    (FieldExtension.baseChange k (AlgebraicClosure k)
      P.obj.right.hom).smallEtaleTopology
    (ModuleCat.{u + 1} Λ)]
variable [∀ G : X.left.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} Λ,
    (etaleRestriction (Compactification.Of.ι P)).op.HasLeftKanExtension G]
variable [∀ G : P.obj.right.left.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} Λ,
    (smallEtalePullback
        (FieldExtension.toSource k (AlgebraicClosure k)
          P.obj.right.hom)).op.HasLeftKanExtension G]
section

variable (hΛ : IsUnit (Nat.card Λ : k))

end

end
