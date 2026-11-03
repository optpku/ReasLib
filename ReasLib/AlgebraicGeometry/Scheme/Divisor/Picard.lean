/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.MeromorphicSection
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard
public import ReasLib.AlgebraicGeometry.Scheme.Normal
import Mathlib.Tactic.CrossRefAttribute

/-!
# The Picard group and the Weil divisor class group

For a locally Noetherian integral scheme, an invertible module determines a Weil divisor class.
This gives the comparison homomorphism from the Picard group to the Weil divisor class group. It is
injective on a normal scheme and is an isomorphism precisely in the locally factorial case.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u})
variable [IsLocallyNoetherian X] [IsIntegral X]

namespace PicardComparison

end PicardComparison

end AlgebraicGeometry.Scheme
