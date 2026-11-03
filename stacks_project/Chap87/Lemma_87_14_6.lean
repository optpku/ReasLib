/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalSpectrum.AffineCompletion
public import ReasLib.AlgebraicGeometry.FormalSpectrum.PowerStages
import StacksCheckRecall

/-!
# Affine formal completions along a closed subset

The source-facing entries below retain the three clauses of the formal
completion result while the reusable constructions are owned by `ReasLib`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Opposite TopologicalSpace TypeCat

noncomputable section

universe u

namespace AlgebraicGeometry.AffineFormalAlgebraicSpace

/- Lemma 87.14.6 (1): If `X \ T` is quasi-compact, then the formal completion
   of `X = Spec(A)` along `T` is adic*. -/

/- Lemma 87.14.6 (2): If `T = V(I)` for a finitely generated ideal `I`, then
   the formal completion is `Spf` of the `I`-adic completion. -/

/- Lemma 87.14.6 (3): If `X = Spec(A)` is Noetherian, then the formal
   completion of `X` along `T` is Noetherian. -/

end AlgebraicGeometry.AffineFormalAlgebraicSpace
