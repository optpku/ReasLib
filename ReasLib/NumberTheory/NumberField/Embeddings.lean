/-
Source: https://github.com/lsernau/grh-lean
GRH compact, Copyright 2026 Anthropic, PBC. See LICENSES/GRH/NOTICE.
-/

import ReasLib.NumberTheory.Adelic.Adeles.CoprimeValuation

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

/-! General lemmas of algebraic number theory (textbook or folklore).

Conjugate pairs and algebraic independence of complex embeddings. -/

open NumberField Polynomial ComplexEmbedding InfinitePlace Finset IsTotallyComplex


variable {E} [Field E] [IsTotallyComplex E]

@[simp, grind] lemma conjugate_ne_self σ : @conjugate E _ σ ≠ σ := complexEmbedding_not_isReal _

@[to_additive] lemma prod_embeddings_eq_prod_pairs [NumberField E]
  [PlaceEmbedding E] {M} [CommMonoid M] (F : (E →+* ℂ) → M) : ∏ σ, F σ = ∏ v, F (Φ v) * F (conjugate
  (Φ v)) := prod_fiberwise _ mk F ▸ by congr!; apply prod_eq_mul <;> grind [mk_Φ, mk_eq_iff]

omit [IsTotallyComplex E] in
lemma roots_map_conjugate (P : E[X]) σ : (P.map (conjugate σ)).roots = (P.map σ).roots.map star :=
  (P.map_map ..).rec ((IsAlgClosed.splits _).roots_map _)

open MvPolynomial RingOfIntegers Finsupp ComplexConjugate Fint Set Fintype

/-- For a number field E and a set ι, the complex functions α ↦ σ(2α_i) on (O_E)^ι, indexed by i in
ι and the embeddings σ of E in ℂ, are algebraically independent over ℂ. -/
lemma NumberField.algebraicIndependent_emb {ι E : Type*} [Field E] [NumberField E] : AlgebraicIndependent ℂ
    fun (p : ι × (E →+* ℂ)) (α : ι → _) ↦ p.2 (2 * α p.1 : 𝓞 E) :=
  algebraicIndependent_iff.2 fun P h ↦ funext fun v ↦ let b := canonicalEmbedding.latticeBasis E
  by simpa [aeval_bind₁, two_mul, by simpa [↓funext_iff] using b.sum_repr] using congr(aeval
      (fun p ↦ b.repr (v ⟨p.1, ·⟩ / 2) p.2) $((funext_set _ (fun _ ↦ infinite_range_of_injective
      Nat.cast_injective) (by simpa [← range_piMap, ← aeval_eq_eval, aeval_bind₁, b, two_mul,
      comp_aeval_apply] using fun z : _ × _ → ℕ ↦ (congr(Pi.evalAlgHom ℂ _ (∑ k, z ⟨·, k⟩ *
      basis E k) $h))) : P.bind₁ (fun (i, σ) ↦ 2 • ∑ k, .X (i, k) * .C (b k σ)) = 0)))
