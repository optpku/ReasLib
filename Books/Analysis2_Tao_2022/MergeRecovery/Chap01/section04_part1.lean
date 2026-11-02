module

public import Analysis2_Tao_2022.Chap01.section04_part1
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Completion
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.UniformSpace.Cauchy
public import Mathlib.Topology.UniformSpace.Completion
public import ReasLib.Analysis.MetricSpace.Completion
public import ReasLib.MergeRecovery.Analysis.MetricSpace.Sequence
public import ReasLib.MergeRecovery.PrivateAccess

@[expose] public section

section

section Chap01
section Section04

open Filter

universe u

/- Definition 1.16 (Subsequences): Let `(X,d)` be a metric space, let `(x^(n))_{n=m}^infty` be a
sequence in `X`, and let `(n_j)` be a strictly increasing sequence of integers with `n_j >= m`
(equivalently, `m <= n_1 < n_2 < n_3 < ...`). The sequence `(x^(n_j))_{j=1}^infty` is called a
subsequence of `(x^(n))_{n=m}^infty`. -/
lemma tendsto_subseq_of_tendsto {X : Type*} [MetricSpace X] (x : ℕ → X) {x0 : X}
    (hx : Tendsto x atTop (nhds x0)) {n : ℕ → ℕ} (hn : StrictMono n) :
    Tendsto (fun j => x (n j)) atTop (nhds x0) := by
  simpa [Function.comp] using! (hx.comp hn.tendsto_atTop)

/- Definition 1.17 (Limit point of a sequence): Let `(X,d)` be a metric space, let `m` be a
starting index, and let `(x^(n))_{n=m}^infty` be a sequence in `X`. A point `L ∈ X` is called a
limit point of `(x^(n))_{n=m}^infty` if for every `N ≥ m` and every `ε > 0` there exists an integer
`n ≥ N` such that `d(x^(n), L) ≤ ε`. -/
theorem source0_completeSpace_subtype_closed {X : Type*} [MetricSpace X] {Y : Set X} :
    (CompleteSpace Y → IsClosed Y) ∧ (CompleteSpace X → IsClosed Y → CompleteSpace Y) := by
  constructor
  · intro hY
    have hcomp : IsComplete Y := (completeSpace_coe_iff_isComplete (s := Y)).1 hY
    exact IsComplete.isClosed hcomp
  · intro hX hY
    have hcomp : IsComplete Y := @IsClosed.isComplete X _ hX Y hY
    exact (completeSpace_coe_iff_isComplete (s := Y)).2 hcomp

/- Proposition 1.21: Let `(X,d)` be a metric space, let `m ∈ ℕ`, and let `(x^(n))_{n=m}^∞` be a
sequence in `X`. Let `L ∈ X`. Assume that `L` is a limit point of the sequence, i.e., for every
`ε > 0` and every `N ≥ m` there exists `n ≥ N` such that `d(x^(n), L) < ε`. Then `L` is an
adherent point of the set `A := {x^(n) : n ≥ m}`, i.e., for every `ε > 0` there exists `a ∈ A`
such that `d(a, L) < ε`.
A limit point of a tail of a sequence is an adherent point of the tail set. -/
theorem cauchySeq_limit_unique {X : Type*} [MetricSpace X] (x : ℕ → X) {x0 y0 : X}
    (hx : CauchySeq x) (hx' : Tendsto x atTop (nhds x0))
    (hy' : Tendsto x atTop (nhds y0)) :
    x0 = y0 := by
  exact tendsto_nhds_unique hx' hy'

/- Definition 1.20 (Completion via formal limits): Let `(X,d)` be a metric space. (1) For every
Cauchy sequence `(x_n)_{n=1}^∞` in `X`, introduce a formal symbol `LIM_{n→∞} x_n`. (2) Define an
equivalence relation `~` on such formal symbols by `LIM x_n ~ LIM y_n` iff
`lim_{n→∞} d(x_n,y_n) = 0`. (3) Define `X̄` to be the set of equivalence classes modulo `~`. (4)
Define `d_{X̄} : X̄ × X̄ → [0,∞)` by `d_{X̄}(LIM x_n, LIM y_n) := lim_{n→∞} d(x_n,y_n)`, where
representatives are chosen from the corresponding equivalence classes. -/
end Section04
end Chap01
end
