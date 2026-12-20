/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FundamentalGroup.GenericPoint
public import Mathlib.AlgebraicGeometry.FunctionField

/-!
# The fundamental-group map from the function field

For an integral scheme, the residue map at the generic point identifies the
function field with the generic residue field. A separable closure of the
function field defines a geometric generic point. The morphism from the
spectrum of the generic stalk to the scheme then induces a continuous
homomorphism between their étale fundamental groups, with these compatible
base points.
-/

@[expose] public section
open AlgebraicGeometry CategoryTheory
noncomputable section
universe u

namespace AlgebraicGeometry.Scheme
variable (X : Scheme.{u}) [IsIntegral X]

/-- The canonical residue map identifies the generic stalk with its residue field. -/
def functionFieldResidueEquiv : X.functionField ≃+* X.residueField (genericPoint X) :=
  RingEquiv.ofBijective (X.residue (genericPoint X)).hom
    ⟨(X.residue (genericPoint X)).hom.injective, IsLocalRing.residue_surjective⟩

/-- The generic residue-point morphism factors through the specified residue map. -/
theorem functionFieldResidue_triangle :
    Spec.map (CommRingCat.ofHom (functionFieldResidueEquiv X).toRingHom) ≫
      X.fromSpecStalk (genericPoint X) = X.fromSpecResidueField (genericPoint X) := rfl

/-- The geometric generic point in the separable closure of the function field. -/
def functionFieldGeometricPoint : Spec (.of (SeparableClosure X.functionField)) ⟶ X :=
  separableClosurePoint X.functionField ≫ X.fromSpecStalk (genericPoint X)

/-- The fundamental-group map of the actual generic stalk morphism. -/
def functionFieldFundamentalMap : ContinuousMonoidHom
    (fundamentalGroup (separableClosurePoint X.functionField))
    (fundamentalGroup (functionFieldGeometricPoint X)) :=
  Hom.fundamentalGroupMap (X.fromSpecStalk (genericPoint X))
    (separableClosurePoint X.functionField)

end AlgebraicGeometry.Scheme
