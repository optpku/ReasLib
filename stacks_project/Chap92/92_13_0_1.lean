/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Extension.Presentation.LichtenbaumSchlessinger
import StacksCheckRecall

/-!
# Lichtenbaum–Schlessinger complex of a polynomial presentation
-/

open Algebra.Presentation.LichtenbaumSchlessinger
open scoped TensorProduct

universe u

/- 92.13.0.1: for a polynomial presentation `P : Algebra.Presentation R S ι σ`,
the complex `Rel/TrivRel ⟶ F ⊗[P.Ring] S ⟶ Ω[P.Ring⁄R] ⊗[P.Ring] S`
has terms in degrees −2, −1, and 0. Its first arrow sends a relation class to its
scalar-extended relation, and its second arrow differentiates the defining polynomials.
The tensor-unit bijection below identifies the degree −2 tensor model with `Rel/TrivRel`;
the other tensor factors are reversed by the canonical `TensorProduct.comm`. -/

