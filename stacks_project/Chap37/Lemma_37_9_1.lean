/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Deformation.Difference
import StacksCheckRecall

@[expose] public section

open CategoryTheory TopologicalSpace
open SheafOfModules.RingedSite
open scoped RelativeDerivation

noncomputable section

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace Hom
namespace Deformation

variable {S X X' Y Y' : Scheme.{u}}

/- Lemma 37.9.1: two morphisms between first-order thickenings over `S` with the same
restriction and the same conormal map differ by an `O_S`-derivation
`O_Y ⟶ a_* C_{X/X'}`; inclusion of its values into `a_* O_{X'}` recovers the difference
of the two ambient structure-sheaf maps. -/

end Deformation
end Hom
end Scheme
end AlgebraicGeometry
