import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_9
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_96594372433546c24088974f




-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

open Bornology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/- Proposition 3.9 is a `bridge/view` statement in the chapter convex-analysis API. Domain
sampling against Definition 3.6, Theorem 3.1, and Theorem 3.3 shows that the relevant owner
surface is already the pair `subdifferential_domain` / `strongDualSubdifferential`, built over the
Chapter 2 owner `effective_domain`; there is no further upstream declaration with the same
conclusion to recall here, so this file should state the proposition directly on that owner API
instead of introducing a parallel wrapper. The literal textbook wording omits the domain condition
`x ∈ subdifferential_domain f`, but that hypothesis is mathematically necessary: if
`x ∉ subdifferential_domain f`, then the subdifferential is empty and hence bounded. The file keeps
that necessary hypothesis explicit in the proposition statement and records the omission only here
in comments. -/
recall effective_domain
recall subdifferential_domain
recall strongDualSubdifferential

/-  Helper for Proposition 3.9: membership in `∂ₛ f(x)` can be checked on `effective_domain f`
through the owner-level subgradient inequality. -/

lemma recovered_0
    (f : E → EReal) (x : E) (g : StrongDual ℝ E) :
    g ∈ ∂ₛf(x) ↔
      x ∈ effective_domain f ∧
        ∀ y ∈ effective_domain f,
          f y ≥ f x + (((g : Module.Dual ℝ E) (y - x) : ℝ) : EReal) := by
  first
  | exact _root_.mem_strongDualSubdifferential_iff_forall_mem_effective_domain
  | exact _root_.mem_strongDualSubdifferential_iff_forall_mem_effective_domain (f := f) (x := x) (g := g)
  | solve | apply _root_.mem_strongDualSubdifferential_iff_forall_mem_effective_domain <;> assumption

#print axioms recovered_0

lemma recovered_1
    (f : E → EReal)
    (hdim :
      Module.finrank ℝ (affineSpan ℝ (effective_domain f)).direction <
        Module.finrank ℝ E) :
    ∃ z : E, ∃ v : StrongDual ℝ E,
      v z ≠ 0 ∧
        ∀ w ∈ (affineSpan ℝ (effective_domain f)).direction,
          ((v : Module.Dual ℝ E) w : ℝ) = 0 := by
  first
  | exact _root_.exists_annihilating_strongDual_of_affineSpan_direction_finrank_lt
  | exact _root_.exists_annihilating_strongDual_of_affineSpan_direction_finrank_lt (f := f) (hdim := hdim)
  | solve | apply _root_.exists_annihilating_strongDual_of_affineSpan_direction_finrank_lt <;> assumption

#print axioms recovered_1

lemma recovered_2
    (f : E → EReal) (x : E) {g v : StrongDual ℝ E}
    (hg : g ∈ ∂ₛf(x))
    (hv : ∀ w ∈ (affineSpan ℝ (effective_domain f)).direction,
      ((v : Module.Dual ℝ E) w : ℝ) = 0)
    (β : ℝ) :
    g + β • v ∈ ∂ₛf(x) := by
  first
  | exact _root_.add_smul_mem_strongDualSubdifferential_of_annihilates_direction
  | exact _root_.add_smul_mem_strongDualSubdifferential_of_annihilates_direction (f := f) (x := x) (g := g) (v := v) (hg := hg) (hv := hv) (β := β)
  | solve | apply _root_.add_smul_mem_strongDualSubdifferential_of_annihilates_direction <;> assumption

#print axioms recovered_2

lemma recovered_3
    {g v : StrongDual ℝ E} {z : E} (hz : v z ≠ 0) :
    ¬ IsBounded (Set.range fun β : ℝ => g + β • v) := by
  first
  | exact _root_.not_isBounded_range_add_smul_of_eval_ne_zero
  | exact _root_.not_isBounded_range_add_smul_of_eval_ne_zero (g := g) (v := v) (z := z) (hz := hz)
  | solve | apply _root_.not_isBounded_range_add_smul_of_eval_ne_zero <;> assumption

#print axioms recovered_3

theorem recovered_4
    (f : E → EReal) (x : E)
    (hdim :
      Module.finrank ℝ (affineSpan ℝ (effective_domain f)).direction <
        Module.finrank ℝ E)
    (hx : x ∈ subdifferential_domain f) :
    ¬ IsBounded (∂ₛ f(x)) := by
  first
  | exact _root_.subdifferential_unbounded_of_dim_lt
  | exact _root_.subdifferential_unbounded_of_dim_lt (f := f) (x := x) (hdim := hdim) (hx := hx)
  | solve | apply _root_.subdifferential_unbounded_of_dim_lt <;> assumption

#print axioms recovered_4
end



end Recovery_F_96594372433546c24088974f
