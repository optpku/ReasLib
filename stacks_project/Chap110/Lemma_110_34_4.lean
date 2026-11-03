/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup.PuncturedProduct
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory

noncomputable section

universe u

/- Lemma 110.34.4: Let k be a field. Let Cᵢ, i = 1, …, n be smooth, projective,
geometrically irreducible curves over k. Let Pᵢ be a rational point of Cᵢ and let Qᵢ be a
point of Cᵢ with residue degree 2. Then the class of P₁ × ⋯ × Pₙ is nonzero in
CH₀(U₁ ×_k ⋯ ×_k Uₙ), where Uᵢ = Cᵢ \ {Qᵢ}. -/

