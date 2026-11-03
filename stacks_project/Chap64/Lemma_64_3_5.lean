/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Frobenius.FiniteField
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.SchemeOverField

universe u v w

/- Lemma 64.3.5 (1): for a sheaf F on X_étale there is a canonical isomorphism
π_X⁻¹ F ≅ F, induced by the small-étale site isomorphism of geometric
Frobenius. -/

/- Lemma 64.3.5 (2): for a sheaf F on X_étale there is a canonical isomorphism
F ≅ (π_X)_* F, induced by restriction along the inverse of the comparison
γ_U = (U.hom, F_U^f). -/

