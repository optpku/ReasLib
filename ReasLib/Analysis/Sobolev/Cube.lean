/-
Integration reference: https://github.com/lsernau/grh-lean
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Sobolev.Trace
public import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # Iterating trace estimates at a corner of a cube -/

public section

open Set ENNReal Fintype Function MeasureTheory MeasureTheory.Measure

set_option maxHeartbeats 2000000 in
/-- Let measurable f_i(x, ω), i words in L, have ‖∂_d f_i‖ ≤ Λ∑_l ‖f_{li}‖ on the cube [0, ε]^D,
0 < ε ≤ 1, for almost all ω. If ∬‖f_i‖² ≤ K on the cube for |i| ≤ |D|, then ∫‖f_∅(0, ω)‖² ≤
(2(1+(|L|Λ)²)/ε)^{|D|}K. -/
theorem Sobolev.trace_cube {Ω L D E : Type*} [MeasurableSpace Ω] {σ : Measure Ω} [SFinite σ]
    [Fintype L] [Fintype D] [DecidableEq D] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (f : List L → (D → ℝ) → Ω → E) (hm : ∀ i, Measurable ↿(f i)) {ε Λ K}
    (hε : 0 < ε) (hε' : ε ≤ 1) (hd : ∀ᵐ ω ∂σ, ∀ i d x t, update x d t ∈ Icc 0 (fun _ ↦ ε) → ∃ c,
    HasDerivAt (fun s => f i (update x d s) ω) c t ∧ ‖c‖ ≤ ∑ l : L, Λ * ‖f (l :: i) (update x d t) ω‖) :
    (∀ i, i.length ≤ card D → ∫⁻ x in Icc 0 fun _ ↦ ε, ∫⁻ ω, ‖f i x ω‖ₑ ^ 2 ∂σ ≤ K) → ∫⁻ ω, ‖f [] 0
    ω‖ₑ ^ 2 ∂σ ≤ .ofReal ((2 / ε * (1 + (card L * Λ) ^ 2)) ^ card D) * K := by
  simp_rw [volume_pi, ← pi_univ_Icc, restrict_pi_pi, lintegral_eq_lmarginal_univ 0, card]
  refine' Finset.univ.induction (by simp) (fun d s e ih K h ↦ (ih (id ..) fun i _ ↦ _).trans_eq _) K
  grw [lmarginal, ← restrict_pi_pi, setLIntegral_mono' _ fun y _ ↦ (lintegral_mono_ae (hd.mono
    fun ω hd ↦ (sobolev_trace hε hε' (hd i d (updateFinset 0 _ y) · ∘ by
    simp_all [Pi.le_def, updateFinset_def]; grind)).trans_eq' (by congr; simp [e, updateFinset]))
    ).trans_eq (lintegral_lintegral_swap (by fun_prop)), restrict_pi_pi, sq_sum_le_card_mul_sum_sq]
  any_goals simp (disch := intros; with_unfolding_all first | positivity | fun_prop) [lmarginal,
    mul_pow, ↓lmarginal_insert' _ _ e, lintegral_finsetSum, ofReal_add, ofReal_sum_of_nonneg] at h ⊢
  grw [h, h] <;> grind; simp [*]; ring
