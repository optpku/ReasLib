module

public import ReasLib.Analysis.Convex.SupportFunction

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/- Helper for Lemma 2.6: an inner-product upper bound on every `b ∈ B` yields the corresponding
upper bound on the primal support function `σ[B]`. -/
#check (SupportFunction.supportFunctionPrimal_le_of_inner_sub_nonpos :
  ∀ (B : Set E) (u p : E), (∀ b ∈ B, inner ℝ u (b - p) ≤ 0) →
    SupportFunction.support_function_primal B u ≤ (inner ℝ u p : EReal))

/- Helper for Lemma 2.6: a point of `A` lying outside a nonempty closed convex set `B` produces
some direction whose primal support function is strictly larger on `A` than on `B`. -/
#check (SupportFunction.existsSupportFunctionGapOfMemNotMemClosedConvex :
  ∀ (A B : Set E) {x : E}, x ∈ A → x ∉ B → B.Nonempty → IsClosed B → Convex ℝ B →
    ∃ u, SupportFunction.support_function_primal B u < SupportFunction.support_function_primal A u)

/- Helper for Lemma 2.6: if two primal support functions agree and the right-hand set is closed
and convex, then the left-hand set is contained in the right-hand set. -/
#check (SupportFunction.subset_of_support_function_eq_of_closed_convex_right :
  ∀ (A B : Set E), IsClosed B → Convex ℝ B →
    SupportFunction.support_function_primal A = SupportFunction.support_function_primal B → A ⊆ B)

-- Proof sketch: if `A = B`, then the primal-space support functions `σ[A]` and `σ[B]` agree by
-- substitution. Conversely, if `σ[A] = σ[B]`, then completeness identifies every continuous linear
-- functional with an inner-product functional via `InnerProductSpace.toDual`. If one set is empty,
-- the common support function is constantly `⊥`, so both sets are empty. Otherwise, if `x ∈ A \ B`,
-- apply strict separation to the closed convex set `B` and the point `x`; transport the
-- separating functional across Fréchet-Riesz to get a vector representation, yielding a
-- contradiction to support-function equality. Symmetry gives the reverse inclusion.

/- Lemma 2.6: two closed convex sets in a real inner product space are equal if and only if their
primal-space support functions `σ[A]` and `σ[B]` agree. This uses the chapter owner
`support_function_primal`, the source-facing specialization of `support_function` along
`InnerProductSpace.toDualMap`; the finite-dimensional Euclidean hypothesis supplies the
Fréchet-Riesz identification with the continuous dual used in the converse direction. -/
#check (SupportFunction.eq_iff_support_function_eq_of_closed_convex :
  ∀ (A B : Set E), IsClosed A → Convex ℝ A → IsClosed B → Convex ℝ B →
    (A = B ↔ SupportFunction.support_function_primal A = SupportFunction.support_function_primal B))

/- Converse direction of Lemma 2.6, exposed as a direct callable theorem: equality of the
primal-space support functions of two closed convex sets forces equality of the sets. -/
#check (SupportFunction.eq_of_support_function_eq_of_closed_convex :
  ∀ (A B : Set E), IsClosed A → Convex ℝ A → IsClosed B → Convex ℝ B →
    SupportFunction.support_function_primal A = SupportFunction.support_function_primal B → A = B)

end
