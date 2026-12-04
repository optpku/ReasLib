/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Deformation.Perturbation.Compatibility
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.Differentials

/-!
# Perturbations and étale morphisms

This module reexports pullback compatibility for perturbations of morphisms between
first-order thickenings. It also brings into scope étale morphisms and the affine
description of relative differentials.
-/

@[expose] public section

open CategoryTheory
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry RelativeDerivation

noncomputable section

universe u

namespace AlgebraicGeometry

open RingedSpace.Hom

namespace Scheme.Hom
namespace Deformation

end Deformation
end Scheme.Hom
end AlgebraicGeometry
