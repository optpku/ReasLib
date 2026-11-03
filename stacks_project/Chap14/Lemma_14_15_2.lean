/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.CostandardSimplex
import StacksCheckRecall

/-!
@stack 017M
-/

@[expose] public section

open CategoryTheory Limits Opposite
open scoped Simplicial SimplexCategory.Truncated

noncomputable section

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C]
variable (k : ℕ) (X : C)

/- The natural-in-source owner behind part (1) is the Mathlib-style representation of the
universe-lifted evaluation-Hom presheaf by the coyoneda-indexed product. -/

/- Lemma 14.15.2 (1): maps from a simplicial object into the indexed product associated to the
costandard `k`-simplex are canonically maps from its value in degree `k` to `X`. -/

/- The equivalence in part (1) evaluates at degree `k` and projects to the identity-indexed
factor. -/

/- Lemma 14.15.2 (3): the simplicial object denoted `Hom(C[k], X)` is the indexed product whose
indexing cosimplicial set is the canonical covariant representable at `⦋k⦌`. -/

/- Restricting the costandard `k`-simplex to the `k`-truncated simplex category is represented
by its top object there. -/

/- The natural-in-source owner behind part (2) transports the generic representation along
the truncation comparison and removes the unnecessary universe lift. -/

/- Lemma 14.15.2 (2): the analogous equivalence for a `k`-truncated simplicial object uses the
top truncated simplex `⦋k, le_rfl⦌ₖ`. -/

/- The truncated equivalence evaluates at the top degree and projects to the factor indexed by
the identity of `⦋k⦌`. -/

end CategoryTheory
