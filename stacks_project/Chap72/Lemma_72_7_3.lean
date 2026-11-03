/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Divisor.MeromorphicSection.Quotient
import StacksCheckRecall

/-!
# Weil divisors of meromorphic sections differ by a principal divisor
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X : AlgebraicSpace S}
variable [IsLocallyNoetherian X] 

/- Lemma 72.7.3: Let `S` be a scheme. Let `X` be a locally Noetherian integral
algebraic space over `S`. Let `L` be an invertible `𝒪_X`-module. Let `s`, `t`
be nonzero meromorphic sections of `L`. Then the Weil divisor identity holds. -/

end AlgebraicGeometry.AlgebraicSpace
