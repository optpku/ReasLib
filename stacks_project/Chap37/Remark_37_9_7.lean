/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Deformation.BaseChange
import StacksCheckRecall

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry RelativeDerivation

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.Deformation

/- Remark 37.9.7 (1): in a cartesian thickening of the base, the conormal map attached to a
lift is uniquely determined by its composite with the pulled-back base conormal map. -/

/- Remark 37.9.7 (2): in the cartesian-base case, a local section of the deformation sheaf
is exactly a `Z'`-morphism whose restriction to the closed subscheme agrees with `a`. -/

/- Remark 37.9.7 (3): the sheaf `Hom_𝒪_X(a^* Ω[Y/Z], C[X/X'])` acts simply
transitively on every set of local lifts in the cartesian-base deformation sheaf. -/

end AlgebraicGeometry.Scheme.Hom.Deformation
