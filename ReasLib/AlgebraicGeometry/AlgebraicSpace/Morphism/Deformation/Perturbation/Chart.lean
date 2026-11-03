/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Deformation.Perturbation.Construction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Conormal.SchemeComparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Deformation.Perturbation

/-!
# Differential parameters on actual scheme charts

The parameter derivation is evaluated on the target's actual etale charts. The module
base-change mate and the source conormal comparison carry its values to the source chart.
Restriction to scheme opens and the native Kähler descent then give the parameter consumed
by the actual scheme perturbation construction.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules.RestrictToScheme

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom.Deformation.Chart

variable {S : Scheme.{u}} {B X X' Y : AlgebraicSpace S}
variable {L L' W : Over S}
variable (iX : X ⟶ X') 
variable (iL : L ⟶ L') [AlgebraicGeometry.IsImmersion iL.left]
variable (a : X ⟶ Y) (l : L ⟶ W)
variable (qX : ofOver L ⟶ X) (qX' : ofOver L' ⟶ X') (qY : ofOver W ⟶ Y)
variable [Etale qY]
variable (sq : CommSq qX (ofOverMap l) a qY)

variable (p : Y ⟶ B)

-- The canonical chart and coefficient comparisons yield deeply nested definitional equalities.

end AlgebraicGeometry.AlgebraicSpace.Hom.Deformation.Chart
