/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommGeometricCochainPullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommCompletedCochainTransport
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.CompactificationChange

/-!
# Inputs for change of compactification

Collects geometric cochain pullback, the completed group-ring cochain setup, and
the pullback formalism for comparing compactifications. The geometric pullback
uses the base change of a morphism over the ground field, while the change of
compactification is formulated using a Cartesian square over the open subscheme.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Action.ModuleCat
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.SchemeOverField
noncomputable section
universe u

namespace NoncommCompactificationTransport
variable {k : Type u} [Field k]
variable (R : Type (u + 1)) [Ring R]
variable (X : SchemeOverField k)
variable (P Q : Compactification.Of (Spec (CommRingCat.of k)) X)
variable (f : Q.obj.right ⟶ P.obj.right)
variable (hcart : IsPullback (𝟙 X.left) (Compactification.Of.ι Q) (Compactification.Of.ι P) f.left)

variable [∀ Y : Scheme.{u}, HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} R)]
variable [∀ {Y Z : Scheme.{u}} (g : Y ⟶ Z) (F : Z.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} R),
  (smallEtalePullback g).op.HasLeftKanExtension F]
variable [∀ {Y Z : Scheme.{u}} (j : Y ⟶ Z) [IsOpenImmersion j] (F : Y.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} R),
  (etaleRestriction j).op.HasLeftKanExtension F]

variable [∀ Y : Scheme.{u}, EnoughInjectives (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} R))]
variable (F : Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} R))

variable [hfinite : Finite R] [hproper : IsProper f.left]

variable [HasDerivedCategory (ModuleCat.{u + 1} (completedGroupRing R Gal(AlgebraicClosure k/k)))]

end NoncommCompactificationTransport
