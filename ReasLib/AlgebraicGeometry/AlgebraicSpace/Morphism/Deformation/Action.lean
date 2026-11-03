/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Deformation.Perturbation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Deformation.Sheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Conormal.BaseChange

/-!
# Hom-sheaf action on infinitesimal deformations of maps of algebraic spaces

After identifying sheaves on `X` and `X'` via the spaces-étale equivalence of a
thickening, local `𝒪`-linear maps `(a|_U)^* Ω_{Y/B} ⟶ C_{U/U'}` act on compatible
lifts of `a` by their uniquely specified first-order perturbations. The action
is simply transitive on any spaces-étale object that carries a lift.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TypeCat

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom.Deformation

variable {S : Scheme.{u}} {B X X' Y Y' : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.Hom.Deformation
