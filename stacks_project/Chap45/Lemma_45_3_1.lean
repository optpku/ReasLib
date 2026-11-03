/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Correspondence.Chow
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry TensorProduct

universe u

namespace AlgebraicGeometry.Correspondence

variable {k : Type u} [Field k]

/- Lemma 45.3.1 (1): composition of rational Chow correspondences is ℚ-linear
in the first correspondence. -/

/- Lemma 45.3.1 (2): composition of rational Chow correspondences is ℚ-linear
in the second correspondence. -/

/- Lemma 45.3.1 (3): composition of rational Chow correspondences is associative
after canonical transport of the grading. -/

/- Lemma 45.3.1 (4): the canonical identification
CH_(-r)(X) ⊗ ℚ ≃ₗ[ℚ] Corr^r(X, Spec k). -/

/- Lemma 45.3.1 (5): under the homological identification, pullback by a
correspondence is composition. -/

/- Lemma 45.3.1 (6): the canonical identification
CH^r(X) ⊗ ℚ ≃ₗ[ℚ] Corr^r(Spec k, X). -/

/- Lemma 45.3.1 (7): under the cohomological identification, pushforward by a
correspondence is composition. -/

/- Lemma 45.3.1 (8): pullback of rational Chow cycles is compatible with
composition of correspondences. -/

/- Lemma 45.3.1 (9): pushforward of rational Chow cycles is compatible with
composition of correspondences. -/

end AlgebraicGeometry.Correspondence
