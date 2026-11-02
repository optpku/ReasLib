module
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Sequences
public import ReasLib.Analysis.MetricSpace.Sequence
public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace
public import ReasLib.Analysis.Complex.Topology
public import Mathlib.Topology.ContinuousMap.Compact

@[expose] public section

section Chap07
section Section03

section

universe u

variable (X : Type u) [PseudoMetricSpace X]

/-- Definition 7.3.1. A sequence in a metric space `(X, d)` is a function
`x : ℕ → X`, written `xₙ` for its terms and `{xₙ}` for the whole sequence. It is
bounded if there exists `p ∈ X` and `B ∈ ℝ` such that `dist p (xₙ) ≤ B` for all
`n`. Equivalently, the image set `{xₙ : n ∈ ℕ}` is bounded. A subsequence of
`{xₙ}` is any sequence of the form `{x_{n_k}}` where `n_{k+1} > n_k` for all
`k`. -/
def MetricSequence (X : Type u) : Type u :=
  ℕ → X

variable {X}

/-- A sequence is bounded when all of its terms lie in a ball of finite radius
around some point of the space. -/
def MetricBoundedSequence (x : MetricSequence X) : Prop :=
  ∃ p : X, ∃ B : ℝ, ∀ n, dist p (x n) ≤ B

/-- A bounded sequence's range lies in a closed ball. -/
lemma range_subset_closedBall_of_boundedSequence (x : MetricSequence X) :
    MetricBoundedSequence (X := X) x →
      ∃ p B, Set.range x ⊆ Metric.closedBall p B := by
  rintro ⟨p, B, hB⟩
  refine ⟨p, B, ?_⟩
  intro y hy
  rcases hy with ⟨n, rfl⟩
  exact (Metric.mem_closedBall).2 (by simpa [dist_comm] using hB n)

/-- A bounded range yields a pointwise distance bound for the sequence. -/
lemma metricBoundedSequence_of_isBounded_range (x : MetricSequence X) :
    Bornology.IsBounded (Set.range x) → MetricBoundedSequence (X := X) x := by
  intro h
  obtain ⟨B, hB⟩ := h.subset_closedBall (x 0)
  refine ⟨x 0, B, ?_⟩
  intro n
  have hx : x n ∈ Set.range x := ⟨n, rfl⟩
  have hx' : x n ∈ Metric.closedBall (x 0) B := hB hx
  exact (Metric.mem_closedBall').1 hx'

/-- The book's notion of a bounded sequence agrees with boundedness of its
range in the bornology of the metric space. -/
theorem metricBoundedSequence_iff_isBounded_range (x : MetricSequence X) :
    MetricBoundedSequence (X := X) x ↔ Bornology.IsBounded (Set.range x) := by
  constructor
  · intro hx
    obtain ⟨p, B, hsub⟩ := range_subset_closedBall_of_boundedSequence (X := X) x hx
    exact (Metric.isBounded_closedBall (x := p) (r := B)).subset hsub
  · intro hx
    exact metricBoundedSequence_of_isBounded_range (X := X) x hx

/-- A subsequence of `x` is obtained by precomposing with a strictly increasing
map of indices. -/
abbrev IsMetricSubsequence (y x : MetricSequence X) : Prop :=
  Function.IsSubsequence y x

/-- Definition 7.3.2. A sequence `{xₙ}` in a metric space converges to a point
`p` if for every `ε > 0` there exists `M ∈ ℕ` such that `dist (xₙ) p < ε` for
all `n ≥ M`. In this case `p` is a limit of the sequence. -/
def MetricConvergesTo (x : MetricSequence X) (p : X) : Prop :=
  ∀ ε > 0, ∃ M : ℕ, ∀ ⦃n⦄, M ≤ n → dist (x n) p < ε

/-- A sequence is convergent when it has a (not necessarily unique) limit. -/
def MetricConvergentSequence (x : MetricSequence X) : Prop :=
  ∃ p : X, MetricConvergesTo (X := X) x p

/-- The book's notion of convergence agrees with the usual filter convergence
of sequences. -/
theorem metricConvergesTo_iff_tendsto (x : MetricSequence X) (p : X) :
    MetricConvergesTo (X := X) x p ↔ Filter.Tendsto x Filter.atTop (nhds p) := by
  simpa [MetricConvergesTo] using (Metric.tendsto_atTop (u := x) (a := p)).symm

/-- A sequence is divergent when it does not converge. -/
def MetricDivergentSequence (x : MetricSequence X) : Prop :=
  ¬ MetricConvergentSequence (X := X) x

/-- Proposition 7.3.3. A convergent sequence in a metric space has a unique
limit. -/
theorem metricConvergentSequence_limit_unique {X : Type u} [MetricSpace X]
    {x : MetricSequence X} {p q : X} (hp : MetricConvergesTo (X := X) x p)
    (hq : MetricConvergesTo (X := X) x q) : p = q := by
  exact tendsto_nhds_unique
    ((metricConvergesTo_iff_tendsto x p).mp hp)
    ((metricConvergesTo_iff_tendsto x q).mp hq)

/-- Proposition 7.3.4. A convergent sequence in a metric space is bounded. -/
theorem metricConvergentSequence_bounded {X : Type u} [PseudoMetricSpace X]
    {x : MetricSequence X} (hx : MetricConvergentSequence (X := X) x) :
    MetricBoundedSequence (X := X) x := by
  obtain ⟨p, hp⟩ := hx
  exact (metricBoundedSequence_iff_isBounded_range x).mpr
    (Metric.isBounded_range_of_tendsto x ((metricConvergesTo_iff_tendsto x p).mp hp))

/-- Nonnegative reals have distance to zero equal to themselves. -/
lemma real_dist_eq_self_of_nonneg {r : ℝ} (hr : 0 ≤ r) : dist r 0 = r := by
  simp [abs_of_nonneg hr]

/-- Distances to a limit point converge to zero. -/
lemma metricConvergesTo_dist_to_zero {X : Type u} [PseudoMetricSpace X]
    {x : MetricSequence X} {p : X} (hx : MetricConvergesTo (X := X) x p) :
    MetricConvergesTo (X := ℝ) (fun n => dist (x n) p) 0 := by
  exact (metricConvergesTo_iff_tendsto _ _).mpr
    (tendsto_iff_dist_tendsto_zero.mp ((metricConvergesTo_iff_tendsto x p).mp hx))

/-- A distance bound by a sequence tending to zero forces convergence. -/
lemma metricConvergesTo_of_dist_le_of_tendsto {X : Type u} [PseudoMetricSpace X]
    {x : MetricSequence X} {p : X} {a : ℕ → ℝ} (ha : ∀ n, dist (x n) p ≤ a n)
    (hat : Filter.Tendsto a Filter.atTop (nhds (0 : ℝ))) :
    MetricConvergesTo (X := X) x p := by
  exact (metricConvergesTo_iff_tendsto x p).mpr
    (tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) ha hat))

/-- Proposition 7.3.5. A sequence in a metric space converges to `p` if and
only if there is a real sequence controlling the distances to `p` that itself
tends to zero. -/
theorem metricConvergesTo_iff_exists_distance_bound {X : Type u} [PseudoMetricSpace X]
    {x : MetricSequence X} {p : X} :
    MetricConvergesTo (X := X) x p ↔
      ∃ a : ℕ → ℝ, (∀ n, dist (x n) p ≤ a n) ∧
        Filter.Tendsto a Filter.atTop (nhds (0 : ℝ)) := by
  rw [metricConvergesTo_iff_tendsto]
  exact Metric.tendsto_iff_exists_distance_bound

/-- Proposition 7.3.6. (i) A subsequence of a sequence converging to `p`
also converges to `p`. (ii) If some tail of a sequence converges to `p`, then
the original sequence converges to `p`. -/
theorem metricConvergesTo_subsequence {X : Type u} [PseudoMetricSpace X]
    {x y : MetricSequence X} {p : X} (hx : MetricConvergesTo (X := X) x p)
    (hy : IsMetricSubsequence (X := X) y x) :
    MetricConvergesTo (X := X) y p := by
  exact (metricConvergesTo_iff_tendsto y p).mpr
    (hy.tendsto ((metricConvergesTo_iff_tendsto x p).mp hx))

theorem metricConvergesTo_of_tail {X : Type u} [PseudoMetricSpace X]
    {x : MetricSequence X} {p : X} {K : ℕ}
    (hx : MetricConvergesTo (X := X) (fun n => x (n + K.succ)) p) :
    MetricConvergesTo (X := X) x p := by
  exact (metricConvergesTo_iff_tendsto x p).mpr
    ((Filter.tendsto_add_atTop_iff_nat K.succ).mp
      ((metricConvergesTo_iff_tendsto _ p).mp hx))

/- The distance between evaluations of two continuous functions is controlled
by their supremum distance. -/
#check (ContinuousMap.dist_apply_le_dist :
  ∀ {a b : ℝ} {h k : C(Set.Icc a b, ℝ)} (x : Set.Icc a b),
    dist (h x) (k x) ≤ dist h k)

/- A uniform pointwise bound on two continuous functions gives a bound on
their supremum distance. -/
#check (ContinuousMap.dist_le :
  ∀ {a b : ℝ} {h k : C(Set.Icc a b, ℝ)} {ε : ℝ}, 0 ≤ ε →
    (dist h k ≤ ε ↔ ∀ x : Set.Icc a b, dist (h x) (k x) ≤ ε))

/-- Example 7.3.7. For continuous real-valued functions on a closed interval
`[a, b]` endowed with the uniform (supremum) norm, convergence of a sequence in
the metric space sense is the same as uniform convergence. -/
theorem uniformConvergence_iff_convergesInSupMetric {a b : ℝ}
    (f : MetricSequence C(Set.Icc a b, ℝ)) (g : C(Set.Icc a b, ℝ)) :
    (∀ ε > 0, ∃ M : ℕ, ∀ ⦃n⦄, M ≤ n → ∀ x : Set.Icc a b,
      dist (f n x) (g x) < ε) ↔
      MetricConvergesTo (X := C(Set.Icc a b, ℝ)) f g := by
  rw [metricConvergesTo_iff_tendsto]
  let e := ContinuousMap.isometryEquivBoundedOfCompact (Set.Icc a b) ℝ
  have hmetric :
      Filter.Tendsto f Filter.atTop (nhds g) ↔
        Filter.Tendsto (fun n => e (f n)) Filter.atTop (nhds (e g)) :=
    e.isometry.tendsto_nhds_iff
  have huniform :
      Filter.Tendsto f Filter.atTop (nhds g) ↔
        TendstoUniformly (fun n => (f n : Set.Icc a b → ℝ)) g Filter.atTop :=
    hmetric.trans BoundedContinuousFunction.tendsto_iff_tendstoUniformly
  simpa only [Metric.tendstoUniformly_iff, Filter.eventually_atTop, dist_comm]
    using huniform.symm

/-- Proposition 7.3.9. A sequence in Euclidean space `ℝⁿ` converges if and
only if each coordinate sequence converges, and the limit vector has the
coordinatewise limits. -/
theorem metricConvergesTo_euclidean_iff_coordinates {n : ℕ}
    (x : MetricSequence (EuclideanSpace ℝ (Fin n)))
    (l : EuclideanSpace ℝ (Fin n)) :
    MetricConvergesTo (X := EuclideanSpace ℝ (Fin n)) x l ↔
      ∀ k : Fin n, MetricConvergesTo (X := ℝ) (fun m => x m k) (l k) := by
  classical
  let hHomeo :=
    PiLp.homeomorph (p := (2 : ENNReal)) (β := fun _ : Fin n => ℝ)
  constructor
  · intro hx k
    have hx' :
        Filter.Tendsto x Filter.atTop (nhds l) :=
      (metricConvergesTo_iff_tendsto (X := EuclideanSpace ℝ (Fin n)) x l).1 hx
    have hxfun :
        Filter.Tendsto (fun m => hHomeo (x m)) Filter.atTop (nhds (hHomeo l)) :=
      (hHomeo.continuous.continuousAt.tendsto.comp hx')
    have hcoordfun :
        ∀ k : Fin n,
          Filter.Tendsto (fun m => hHomeo (x m) k) Filter.atTop
            (nhds ((hHomeo l) k)) :=
      (tendsto_pi_nhds).1 hxfun
    have hcoord :
        ∀ k : Fin n,
          Filter.Tendsto (fun m => x m k) Filter.atTop (nhds (l k)) :=
      fun k => by
        simpa [hHomeo] using! hcoordfun k
    exact
      (metricConvergesTo_iff_tendsto (X := ℝ) (fun m => x m k) (l k)).2 (hcoord k)
  · intro h
    have hcoord :
        ∀ k : Fin n,
          Filter.Tendsto (fun m => x m k) Filter.atTop (nhds (l k)) :=
      fun k =>
        (metricConvergesTo_iff_tendsto (X := ℝ) (fun m => x m k) (l k)).1 (h k)
    have hxfun :
        Filter.Tendsto (fun m => hHomeo (x m)) Filter.atTop (nhds (hHomeo l)) :=
      (tendsto_pi_nhds).2 (by
        intro k
        simpa [hHomeo] using! hcoord k)
    have hx : Filter.Tendsto x Filter.atTop (nhds l) := by
      have := (hHomeo.symm.continuous.continuousAt.tendsto.comp hxfun)
      simpa [hHomeo] using! this
    exact
      (metricConvergesTo_iff_tendsto (X := EuclideanSpace ℝ (Fin n)) x l).2 hx

/-- A sequence in `ℝⁿ` converges exactly when every coordinate sequence
converges. In this case the limit is the vector of the coordinate limits. -/
theorem convergent_euclidean_iff_coordinates {n : ℕ}
    (x : MetricSequence (EuclideanSpace ℝ (Fin n))) :
    MetricConvergentSequence (X := EuclideanSpace ℝ (Fin n)) x ↔
      ∀ k : Fin n, MetricConvergentSequence (X := ℝ) (fun m => x m k) := by
  simpa only [MetricConvergentSequence, metricConvergesTo_iff_tendsto]
    using (EuclideanSpace.exists_tendsto_iff_coordinates (F := Filter.atTop) x)

/-- Convergence of complex numbers is equivalent to convergence of the
real and imaginary parts. -/
lemma tendsto_complex_iff_real_im (z : MetricSequence ℂ) (x y : ℝ) :
    Filter.Tendsto z Filter.atTop (nhds (x + y * Complex.I)) ↔
      Filter.Tendsto (fun n => (z n).re) Filter.atTop (nhds x) ∧
        Filter.Tendsto (fun n => (z n).im) Filter.atTop (nhds y) := by
  simpa using
    (Complex.tendsto_iff_re_im (F := Filter.atTop) (z := z)
      (p := x + y * Complex.I))

/-- Example 7.3.10. In the complex plane viewed as `ℝ²`, a sequence
`zₙ = xₙ + i yₙ` converges to `x + i y` if and only if the real parts converge
to `x` and the imaginary parts converge to `y`. -/
theorem metricConvergesTo_complex_iff_re_im (z : MetricSequence ℂ) (x y : ℝ) :
    MetricConvergesTo (X := ℂ) z (x + y * Complex.I) ↔
      MetricConvergesTo (X := ℝ) (fun n => (z n).re) x ∧
        MetricConvergesTo (X := ℝ) (fun n => (z n).im) y := by
  simpa only [metricConvergesTo_iff_tendsto] using tendsto_complex_iff_real_im z x y

lemma metricConvergesTo_eventually_mem_open {x : MetricSequence X} {p : X} {U : Set X}
    (hx : MetricConvergesTo (X := X) x p) (hUopen : IsOpen U) (hpU : p ∈ U) :
    ∃ M : ℕ, ∀ ⦃n⦄, M ≤ n → x n ∈ U := by
  obtain ⟨M, hM⟩ := tendsto_atTop_nhds.mp
    ((metricConvergesTo_iff_tendsto x p).mp hx) U hpU hUopen
  exact ⟨M, fun {n} hn => hM n hn⟩

lemma tendsto_of_eventually_mem_open {x : MetricSequence X} {p : X}
    (hx : ∀ {U : Set X}, IsOpen U → p ∈ U →
      ∃ M : ℕ, ∀ ⦃n⦄, M ≤ n → x n ∈ U) :
    Filter.Tendsto x Filter.atTop (nhds p) := by
  exact tendsto_atTop_nhds.mpr fun U hpU hUopen => by
    obtain ⟨M, hM⟩ := hx hUopen hpU
    exact ⟨M, fun n hn => hM hn⟩

/-- Proposition 7.3.11. A sequence in a metric space converges to `p` exactly
when eventually all of its terms lie in every open neighborhood of `p`. -/
theorem metricConvergesTo_iff_eventually_mem_nhds {x : MetricSequence X} {p : X} :
    MetricConvergesTo (X := X) x p ↔
      ∀ {U : Set X}, IsOpen U → p ∈ U →
        ∃ M : ℕ, ∀ ⦃n⦄, M ≤ n → x n ∈ U := by
  constructor
  · intro hx U hUopen hpU
    exact
      metricConvergesTo_eventually_mem_open (X := X) (x := x) (p := p)
        (U := U) hx hUopen hpU
  · intro hx
    have ht : Filter.Tendsto x Filter.atTop (nhds p) :=
      tendsto_of_eventually_mem_open (X := X) (x := x) (p := p) hx
    exact (metricConvergesTo_iff_tendsto (X := X) x p).2 ht

/-- Proposition 7.3.12. In a metric space, a closed set contains the limit of
a convergent sequence of its points. -/
theorem mem_closed_of_converges {X : Type u} [PseudoMetricSpace X] {E : Set X}
    (hE : IsClosed E) {x : MetricSequence X} (hx : ∀ n, x n ∈ E) {p : X}
    (hxlim : MetricConvergesTo (X := X) x p) : p ∈ E := by
  exact hE.mem_of_tendsto ((metricConvergesTo_iff_tendsto x p).mp hxlim)
    (Filter.Eventually.of_forall hx)

/-- Proposition 7.3.13. A point lies in the closure of a set in a metric space
exactly when it is the limit of a sequence of points from that set. -/
theorem mem_closure_iff_metricConvergesTo_seq {X : Type u} [PseudoMetricSpace X]
    {A : Set X} {p : X} :
    p ∈ closure A ↔ ∃ x : MetricSequence X,
      (∀ n, x n ∈ A) ∧ MetricConvergesTo (X := X) x p := by
  simpa only [MetricSequence, metricConvergesTo_iff_tendsto]
    using (mem_closure_iff_seq_limit (s := A) (a := p))

end

end Section03
end Chap07
