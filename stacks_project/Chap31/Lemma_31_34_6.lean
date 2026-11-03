/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Blowup.Denominator
import StacksCheckRecall

open CategoryTheory

noncomputable section

universe u

/- The complement of the denominator ideal is the maximal open locus on which
the meromorphic section is regular. -/

/- Lemma 31.34.6 (1): the blowup of the denominator ideal of a regular
meromorphic section on a locally Noetherian scheme is admissible over the
maximal open locus where the section is regular. -/

/- Lemma 31.34.6 (2): on that blowup there is an effective Cartier divisor
`D` and an isomorphism `b^*ℒ ≅ 𝒪(D-E)` carrying the pulled-back meromorphic
section to `1_D ⊗ (1_E)⁻¹`. -/

