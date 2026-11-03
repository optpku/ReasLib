/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.Comparison
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.SheafRestriction

/-!
# Inverse-image comparison of small étale sheaves

A morphism `φ : x ⟶ y` of a category fibred in groupoids, lying over
`a : U ⟶ V`, induces the inverse-image comparison
`a_small⁻¹(F|_{V_étale}) ⟶ F|_{U_étale}` as the sheaf-adjunction adjunct of
the existing pushforward comparison `comparisonPush`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor
open AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} {X : GroupoidsOver S}
variable {x y : X.total} (φ : x ⟶ y)
variable [HasWeakSheafify (X.p.obj x).left.smallEtaleTopology (Type (u + 1))]
variable [∀ P : (X.p.obj y).left.Etaleᵒᵖ ⥤ Type (u + 1),
    (smallEtalePullback (X.p.map φ).left).op.HasLeftKanExtension P]

end AlgebraicGeometry.GroupoidsOver
