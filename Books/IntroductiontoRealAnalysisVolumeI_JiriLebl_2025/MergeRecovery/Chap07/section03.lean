import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap07.section03
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Bounded
import ReasLib.MergeRecovery.PrivateAccess

section

section Chap07
section Section03

section

universe u

variable (X : Type u) [PseudoMetricSpace X]

/- Definition 7.3.1. A sequence in a metric space `(X, d)` is a function
`x : ℕ → X`, written `xₙ` for its terms and `{xₙ}` for the whole sequence. It is
bounded if there exists `p ∈ X` and `B ∈ ℝ` such that `dist p (xₙ) ≤ B` for all
`n`. Equivalently, the image set `{xₙ : n ∈ ℕ}` is bounded. A subsequence of
`{xₙ}` is any sequence of the form `{x_{n_k}}` where `n_{k+1} > n_k` for all
`k`. -/
variable {X}

/- A sequence is bounded when all of its terms lie in a ball of finite radius
around some point of the space. -/
theorem source0_metricConvergentSequence_limit_unique {X : Type u} [MetricSpace X]
    {x : MetricSequence X} {p q : X} (hp : MetricConvergesTo (X := X) x p)
    (hq : MetricConvergesTo (X := X) x q) : p = q := by
  classical
  have hε : ∀ ε > 0, dist p q < ε := by
    intro ε hεpos
    obtain ⟨M1, hM1⟩ := hp (ε / 2) (by have h := half_pos hεpos; linarith)
    obtain ⟨M2, hM2⟩ := hq (ε / 2) (by have h := half_pos hεpos; linarith)
    let n := Nat.max M1 M2
    have hx1 : dist p (x n) < ε / 2 := by
      have hx := hM1 (n := n) (Nat.le_max_left _ _)
      simpa [n, dist_comm] using hx
    have hx2 : dist (x n) q < ε / 2 := by
      have hx := hM2 (n := n) (Nat.le_max_right _ _)
      simpa [n] using hx
    have htriangle :
        dist p q ≤ dist p (x n) + dist (x n) q := by
      have := dist_triangle (x := p) (y := x n) (z := q)
      simpa [n] using this
    have hsum : dist p (x n) + dist (x n) q < ε := by
      have hlt : dist p (x n) + dist (x n) q < ε / 2 + ε / 2 :=
        add_lt_add hx1 hx2
      have hadd : ε / 2 + ε / 2 = ε := by ring
      simpa [hadd] using hlt
    exact lt_of_le_of_lt htriangle hsum
  have hzero : dist p q = 0 := by
    by_contra hne
    have hpos : 0 < dist p q := lt_of_le_of_ne (dist_nonneg) (by simpa [eq_comm] using hne)
    have hlt := hε (dist p q / 2) (by have h := half_pos hpos; linarith)
    linarith
  exact dist_eq_zero.mp hzero

/- Proposition 7.3.4. A convergent sequence in a metric space is bounded. -/
lemma dist_eval_le_sup {a b : ℝ} (h k : C(Set.Icc a b, ℝ)) (x : Set.Icc a b) :
    dist (h x) (k x) ≤ dist h k := by
  have hle := ContinuousMap.norm_coe_le_norm (f := h - k) x
  simpa [dist_eq_norm, sub_eq_add_neg] using hle

/- A uniform pointwise bound on two continuous functions gives a bound on
their supremum distance. -/
lemma sup_norm_le_of_pointwise {a b : ℝ} (h k : C(Set.Icc a b, ℝ)) {ε : ℝ}
    (hε : 0 ≤ ε) (hpoint : ∀ x : Set.Icc a b, dist (h x) (k x) ≤ ε) :
    dist h k ≤ ε := by
  have hpoint' : ∀ x : Set.Icc a b, ‖(h - k) x‖ ≤ ε := by
    intro x
    simpa [dist_eq_norm, sub_eq_add_neg] using hpoint x
  have hnorm : ‖h - k‖ ≤ ε :=
    (ContinuousMap.norm_le (f := h - k) hε).2 hpoint'
  simpa [dist_eq_norm] using hnorm

/- Example 7.3.7. For continuous real-valued functions on a closed interval
`[a, b]` endowed with the uniform (supremum) norm, convergence of a sequence in
the metric space sense is the same as uniform convergence. -/
end

end Section03
end Chap07
