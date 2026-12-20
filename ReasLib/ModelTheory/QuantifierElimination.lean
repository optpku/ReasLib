/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.ModelTheory.Complexity

/-!
# Quantifier elimination and elementary embeddings

Suppose every first-order formula with finitely many free variables is equivalent to
a quantifier-free formula uniformly across the models of a theory. An embedding
between two models then preserves and reflects satisfaction of every formula,
because it preserves and reflects satisfaction of the quantifier-free replacement.
The resulting elementary embedding agrees pointwise with the original embedding.
-/

public section

open FirstOrder

universe u v w

namespace FirstOrder.Language.Theory

/-- If each formula with finitely many free variables is equivalent to a single
quantifier-free formula across all models of a theory, every embedding between such
models agrees pointwise with an elementary embedding. -/
lemma exists_elementaryEmbedding_of_quantifierElimination {L : Language.{u, v}} {T : L.Theory}
    (eliminate : ∀ {n : ℕ} (formula : L.Formula (Fin n)), ∃ qf : L.Formula (Fin n),
      qf.IsQF ∧ ∀ (A : T.ModelType.{u, v, w}) (values : Fin n → A),
        formula.Realize values ↔ qf.Realize values)
    (A B : T.ModelType.{u, v, w}) (embed : A ↪[L] B) : ∃ e : A ↪ₑ[L] B, ∀ a, e a = embed a := by
  -- Replace a formula by the same quantifier-free formula in both models.
  refine ⟨{ toFun := embed, map_formula' := ?_ }, fun _ ↦ rfl⟩
  intro n formula values
  obtain ⟨qf, quantifierFree, equivalent⟩ := eliminate formula
  have emptyTuple : embed ∘ (default : Fin 0 → A) = (default : Fin 0 → B) :=
    Subsingleton.elim _ _
  have preservesQF : qf.Realize (embed ∘ values) ↔ qf.Realize values := by
    unfold Formula.Realize
    rw [← emptyTuple]
    exact quantifierFree.realize_embedding embed
  exact (equivalent B _).trans (preservesQF.trans (equivalent A _).symm)

end FirstOrder.Language.Theory
