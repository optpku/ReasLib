module

public import Mathlib.Algebra.Order.Group.Unbundled.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.ConditionallyCompletePartialOrder.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Abel

namespace ReasLib.Optimization.Duality

universe u v

variable {E : Type u} {U : Type v} {α : Type*} [AddCommGroup α] [Preorder α]
  [AddLeftMono α] [AddRightMono α]

/-- Under the pointwise primal lower bound `fStar ≤ f xN`, dual upper bound
`φ uHat ≤ φStar`, and weak duality `φStar ≤ fStar`, the sum of the primal and dual
deviations lies in the closed interval from zero to the primal-dual gap
`f xN - φ uHat`. If this gap is at most the residual `rN`, the conclusion also
records that upper bound. The two local bounds make the deviations nonnegative,
and the gap exceeds their sum by the nonnegative difference `fStar - φStar`. -/
public theorem decomposition_mem_Icc_and_gap_le
    {f : E → α} {φ : U → α} {xN : E} {uHat : U} {fStar φStar rN : α}
    (h_primal : fStar ≤ f xN) (h_dual : φ uHat ≤ φStar)
    (h_weak_duality : φStar ≤ fStar)
    (h_gap : f xN - φ uHat ≤ rN) :
    (f xN - fStar) + (φStar - φ uHat) ∈ Set.Icc 0 (f xN - φ uHat) ∧
      f xN - φ uHat ≤ rN := by
  have h_primal_gap : 0 ≤ f xN - fStar := sub_nonneg.mpr h_primal
  have h_dual_gap : 0 ≤ φStar - φ uHat := sub_nonneg.mpr h_dual
  have h_nonneg : 0 ≤ (f xN - fStar) + (φStar - φ uHat) :=
    add_nonneg h_primal_gap h_dual_gap
  have h_le_gap : (f xN - fStar) + (φStar - φ uHat) ≤ f xN - φ uHat := by
    calc
      (f xN - fStar) + (φStar - φ uHat) = (f xN - φ uHat) + (φStar - fStar) := by
        abel
      _ ≤ (f xN - φ uHat) + 0 := by
        exact add_le_add_right (sub_nonpos.mpr h_weak_duality) (f xN - φ uHat)
      _ = f xN - φ uHat := by simp
  refine ⟨?_, h_gap⟩
  rw [Set.mem_Icc]
  exact ⟨h_nonneg, h_le_gap⟩

section

open Filter

variable {E : Type u} {U : Type v} {P : Set E}
variable (δ : ℕ → E → ℝ) (hatf : ℕ → ℝ) (φ : U → ℝ) (uHat : ℕ → U)
variable (fStar φStar : ℝ) (r : ℕ → ℝ)
variable
    (h_primal_lower : ∀ N, fStar ≤ hatf N)
    (h_dual_upper_uHat : ∀ N, φ (uHat N) ≤ φStar)
    (h_weak_duality : φStar ≤ fStar)

include h_primal_lower h_dual_upper_uHat h_weak_duality

/-- Under the primal lower bound, dual upper bound, and weak duality, the sum of the primal
and dual deviations at each stage lies in the closed interval from zero to the primal-dual gap.
If the gap is bounded by the certificate supremum `sSup (δ N '' P)` and that supremum is at most
`r N`, then the gap is also at most `r N`. -/
public theorem decomposition_mem_Icc_and_gap_le_of_certificate_sSup
    (h_gap_le_sSup_delta : ∀ N, hatf N - φ (uHat N) ≤ sSup (δ N '' P))
    (h_sSup_delta_le : ∀ N, sSup (δ N '' P) ≤ r N)
    (N : ℕ) :
    (hatf N - fStar) + (φStar - φ (uHat N)) ∈ Set.Icc 0 (hatf N - φ (uHat N)) ∧
      hatf N - φ (uHat N) ≤ r N := by
  exact decomposition_mem_Icc_and_gap_le (f := hatf) (φ := φ) (xN := N) (uHat := uHat N)
    (h_primal_lower N) (h_dual_upper_uHat N) h_weak_duality
    (le_trans (h_gap_le_sSup_delta N) (h_sSup_delta_le N))

/-- Under the primal lower bound, dual upper bound, and weak duality, suppose each stage's
primal-dual gap is bounded by an attained certificate maximum `δMax N` with `δMax N ≤ r N`.
Then the sum of the primal and dual deviations lies in the closed interval from zero to the gap,
and the gap is at most `r N`. -/
public theorem decomposition_mem_Icc_and_gap_le_of_certificate_max
    (δMax : ℕ → ℝ)
    (hδMax : ∀ N, IsGreatest (δ N '' P) (δMax N))
    (h_gap_le_δMax : ∀ N, hatf N - φ (uHat N) ≤ δMax N)
    (h_δMax_le : ∀ N, δMax N ≤ r N)
    (N : ℕ) :
    (hatf N - fStar) + (φStar - φ (uHat N)) ∈ Set.Icc 0 (hatf N - φ (uHat N)) ∧
      hatf N - φ (uHat N) ≤ r N := by
  have h_gap_le_sSup_delta : ∀ n, hatf n - φ (uHat n) ≤ sSup (δ n '' P) := by
    intro n
    simpa [(hδMax n).csSup_eq] using h_gap_le_δMax n
  have h_sSup_delta_le : ∀ n, sSup (δ n '' P) ≤ r n := by
    intro n
    simpa [(hδMax n).csSup_eq] using h_δMax_le n
  exact decomposition_mem_Icc_and_gap_le_of_certificate_sSup
    δ hatf φ uHat fStar φStar r h_primal_lower h_dual_upper_uHat h_weak_duality
    h_gap_le_sSup_delta h_sSup_delta_le N

/-- Under the primal lower bound, dual upper bound, and weak duality, the stagewise
primal-dual gap converges to zero if it is bounded by the certificate supremum and the supremum
is bounded by a residual sequence `r` converging to zero. -/
public theorem gap_tendsto_zero_of_certificate_sSup
    (h_gap_le_sSup_delta : ∀ N, hatf N - φ (uHat N) ≤ sSup (δ N '' P))
    (h_sSup_delta_le : ∀ N, sSup (δ N '' P) ≤ r N)
    (hr_tendsto : Tendsto r atTop (nhds 0)) :
    Tendsto (fun N ↦ hatf N - φ (uHat N)) atTop (nhds 0) := by
  have h_step (N : ℕ) :=
    decomposition_mem_Icc_and_gap_le_of_certificate_sSup
      δ hatf φ uHat fStar φStar r h_primal_lower h_dual_upper_uHat h_weak_duality
      h_gap_le_sSup_delta h_sSup_delta_le N
  refine squeeze_zero ?_ (fun N ↦ (h_step N).2) hr_tendsto
  intro N
  have h_mem := Set.mem_Icc.mp (h_step N).1
  exact le_trans h_mem.1 h_mem.2

/-- Under the primal lower bound, dual upper bound, and weak duality, the stagewise
primal-dual gap converges to zero if it is bounded by attained certificate maxima `δMax N`
which are themselves bounded above by a residual sequence `r` converging to zero. -/
public theorem gap_tendsto_zero_of_certificate_max
    (δMax : ℕ → ℝ)
    (hδMax : ∀ N, IsGreatest (δ N '' P) (δMax N))
    (h_gap_le_δMax : ∀ N, hatf N - φ (uHat N) ≤ δMax N)
    (h_δMax_le : ∀ N, δMax N ≤ r N)
    (hr_tendsto : Tendsto r atTop (nhds 0)) :
    Tendsto (fun N ↦ hatf N - φ (uHat N)) atTop (nhds 0) := by
  have h_gap_le_sSup_delta : ∀ n, hatf n - φ (uHat n) ≤ sSup (δ n '' P) := by
    intro n
    simpa [(hδMax n).csSup_eq] using h_gap_le_δMax n
  have h_sSup_delta_le : ∀ n, sSup (δ n '' P) ≤ r n := by
    intro n
    simpa [(hδMax n).csSup_eq] using h_δMax_le n
  exact gap_tendsto_zero_of_certificate_sSup
    δ hatf φ uHat fStar φStar r h_primal_lower h_dual_upper_uHat h_weak_duality
    h_gap_le_sSup_delta h_sSup_delta_le hr_tendsto

end

end ReasLib.Optimization.Duality
