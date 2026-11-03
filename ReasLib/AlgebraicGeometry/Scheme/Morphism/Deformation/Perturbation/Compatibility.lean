/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Differentials
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Deformation.Perturbation

/-!
# Compatibility of perturbations under pullback

Compatible maps on relative differentials and conormal sheaves preserve commutative squares
of perturbed morphisms between first-order thickenings.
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
