/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommCompactificationTransport
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Proper

/-!
# Inputs for identity compactifications

Re-exports change of compactification for étale cochains with ring coefficients,
including the Cartesian condition on the open subscheme. It also exposes
properness for locally projective morphisms and descent of projectivity through
separated postcomposition, supplying the properness input when a projective
curve serves as its own compactification.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.SchemeOverField
noncomputable section
universe u

namespace NoncommIdentityCompactification
variable {k : Type u} [Field k]
variable (R : Type (u + 1)) [Ring R]
variable (X : SchemeOverField k) 

variable [∀ Y : Scheme.{u}, HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} R)]
variable [∀ {Y Z : Scheme.{u}} (f : Y ⟶ Z) (F : Z.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} R),
  (smallEtalePullback f).op.HasLeftKanExtension F]
variable  [QuasiSeparatedSpace X.left]

variable [HasDerivedCategory (ModuleCat.{u + 1}
  (completedGroupRing R Gal(AlgebraicClosure k/k)))]

end NoncommIdentityCompactification
