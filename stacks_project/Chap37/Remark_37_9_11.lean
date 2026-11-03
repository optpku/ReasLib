/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Deformation.Perturbation.Compatibility
import StacksCheckRecall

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

/- Remark 37.9.11: perturbing the horizontal morphisms in compatible diagrams of
first-order thickenings preserves the primed commutative square, without assuming the
morphisms between the schemes or bases are étale, provided the two perturbation maps are
compatible under the canonical differential and conormal comparisons.
-/
end Deformation
end Scheme.Hom
end AlgebraicGeometry
