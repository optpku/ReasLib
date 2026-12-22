/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommIntrinsicDualStalk
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommCharacterRoots
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommCompactTensor
public import ReasLib.Algebra.Homology.DerivedCategory.Ext.Adjunction
public import ReasLib.CategoryTheory.Action.ModuleCat.OpenStabilizer.ChangeOfScalars
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommCompletedAction
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.CompactDegreePlacement

/-!
# The geometric model for arithmetic dual stalks

`NoncommArithmeticDualStalk.geometricModel` equips the geometric base
change of a scheme over `k` with its structure over the algebraic closure
of `k`. It inherits connectedness from the geometric base change. A
geometric point of this model supplies a map from the algebraic closure
to the point's field for evaluating roots of unity in the arithmetic
dual stalk construction.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Action.ModuleCat
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.SchemeOverField
noncomputable section
universe u

namespace NoncommArithmeticDualStalk
variable {k : Type u} [Field k]
variable (R : Type (u + 1)) [Ring R] [Finite R]
variable (X : SchemeOverField k)
variable [ConnectedSpace X.left] [ConnectedSpace (geometricBaseChange X)]
variable [ConnectedSpace (Spec (CommRingCat.of k))]
variable [CompactSpace X.left] [QuasiSeparatedSpace X.left]
variable (η : GeometricPoint (geometricBaseChange X))

variable [HasWeakSheafify X.left.smallEtaleTopology (ModuleCat.{u + 1} R)]
variable [∀ U : X.left.Etale, HasWeakSheafify (X.left.smallEtaleTopology.over U) (ModuleCat.{u + 1} R)]
variable [HasWeakSheafify X.left.smallEtaleTopology
  (ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} (Nat.card R)))]
variable [∀ U : X.left.Etale, HasWeakSheafify (X.left.smallEtaleTopology.over U)
  (ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} (Nat.card R)))]
variable [HasSheafify X.left.smallEtaleTopology AddCommGrpCat.{u + 1}]
variable (hR : IsUnit (Nat.card R : k))

/-- The geometric base change only supplies the specified embedding of kbar
into the point's field. The sheaf germ itself remains on arithmetic X. -/
abbrev geometricModel : SchemeOverField (AlgebraicClosure k) :=
  Over.mk (FieldExtension.toBase k (AlgebraicClosure k) X.hom)

/-- This model has the same underlying geometric base-change space. -/
instance geometricModel_connected : ConnectedSpace (geometricModel X).left :=
  inferInstanceAs (ConnectedSpace (geometricBaseChange X))

end NoncommArithmeticDualStalk
