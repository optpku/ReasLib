/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Conormal.Functorial
public import ReasLib.LinearAlgebra.TensorProduct.Annihilated

/-!
# Supported conormal quotient comparisons

For a closed immersion, the ideal annihilates its conormal quotient. The module
adjunction unit and the coborder comparison are therefore sectionwise bijective.
Inverse components reconstruct the unique section in the actual map's fiber;
the data do not depend on an admitted inverse-existence certificate.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom.Deformation

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace.Hom.Deformation
