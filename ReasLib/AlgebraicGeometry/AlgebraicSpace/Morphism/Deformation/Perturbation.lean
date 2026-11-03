/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Deformation.Difference
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Differentials.Pullback

/-!
# Perturbations of morphisms of first-order thickenings of algebraic spaces

A linear map from pulled-back relative differentials to the conormal sheaf
prescribes a unique perturbation with the same reduced map and conormal map.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom

variable {S : Scheme.{u}}

namespace Deformation

end Deformation

end AlgebraicGeometry.AlgebraicSpace.Hom
