module


public import ReasLib.Topology.UniformSpace.UniformConvergence
public import ReasLib.Topology.BoundedFunction

@[expose] public section

open scoped Topology
open Filter

section Chap03
section Section03

/-- Theorem 3.3.1: [Uniform limits preserve continuity I] Suppose `(X, d_X)` and `(Y, d_Y)` are
metric spaces, `f^{(n)} : X → Y` converges uniformly to `f : X → Y`, and `x0 ∈ X`. If each
`f^{(n)}` is continuous at `x0`, then `f` is continuous at `x0`. -/
theorem uniformLimit_continuousAt
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {fseq : ℕ → X → Y} {f : X → Y} (h_unif : TendstoUniformly fseq f atTop)
    (x0 : X) (hcont : ∀ n, ContinuousAt (fseq n) x0) :
    ContinuousAt f x0 := by
  exact h_unif.continuousAt x0 hcont

/-- Theorem 3.3.2: [Uniform limits preserve continuity] Suppose `(X, d_X)` and `(Y, d_Y)` are
metric spaces and `f^{(n)} : X → Y` converges uniformly to `f : X → Y`. If each `f^{(n)}` is
continuous at every point of `X`, then `f` is continuous at every point of `X`. -/
theorem uniformLimit_continuous
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {fseq : ℕ → X → Y} {f : X → Y} (h_unif : TendstoUniformly fseq f atTop)
    (hcont : ∀ n, Continuous (fseq n)) :
    Continuous f := by
  exact h_unif.continuous (Eventually.of_forall hcont).frequently

/- Helper for Proposition 3.3.3: the comap filter at an adherent point is nontrivial.
The forward implication is the stated adherent-point result. -/
#check (mem_closure_iff_comap_neBot :
  ∀ {X : Type*} [TopologicalSpace X] {E : Set X} {x0 : X},
    x0 ∈ closure E ↔ (Filter.comap (fun x : E => (x : X)) (𝓝 x0)).NeBot)

/- Helper for Proposition 3.3.3: convert a limit into an eventual distance bound.
The forward implication gives the eventual bound, in particular for metric X. -/
#check (Metric.tendsto_nhds :
  ∀ {X Y : Type*} [MetricSpace Y] {F : Filter X} {g : X → Y} {l : Y},
    Tendsto g F (𝓝 l) ↔ ∀ ε > 0, {x : X | dist (g x) l < ε} ∈ F)

/-- Helper for Proposition 3.3.3: the sequence of limits `ℓ` is Cauchy. -/
lemma helperForProp_3_3_3_cauchySeq_ell
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {E : Set X} {fseq : ℕ → E → Y} {f : E → Y} (h_unif : TendstoUniformly fseq f atTop)
    (x0 : X) (hx0 : x0 ∈ closure E) (ℓ : ℕ → Y)
    (hlim :
      ∀ n, Tendsto (fseq n)
        (Filter.comap (fun x : E => (x : X)) (𝓝 x0)) (𝓝 (ℓ n))) :
    CauchySeq ℓ := by
  exact h_unif.cauchySeq_of_tendsto (mem_closure_iff_comap_neBot.1 hx0) ℓ hlim

/-- Helper for Proposition 3.3.3: the uniform limit has the expected limit at `x0`. -/
lemma helperForProp_3_3_3_tendsto_f_limit
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {E : Set X} {fseq : ℕ → E → Y} {f : E → Y} (h_unif : TendstoUniformly fseq f atTop)
    (x0 : X) (ℓ : ℕ → Y)
    (hlim :
      ∀ n, Tendsto (fseq n)
        (Filter.comap (fun x : E => (x : X)) (𝓝 x0)) (𝓝 (ℓ n)))
    {l : Y} (hl : Tendsto ℓ atTop (𝓝 l)) :
    Tendsto f (Filter.comap (fun x : E => (x : X)) (𝓝 x0)) (𝓝 l) := by
  exact h_unif.tendsto_of_eventually_tendsto (Eventually.of_forall hlim) hl

/-- Proposition 3.3.3: [Interchange of limits and uniform limits] Let `(X, d_X)` and `(Y, d_Y)`
be metric spaces with `Y` complete, let `E ⊆ X`, and let `f^{(n)} : E → Y` converge uniformly on
`E` to `f : E → Y`. If `x0` is an adherent point of `E` and each `f^{(n)}` has a limit at `x0`
along `E` equal to `ℓ n`, then `ℓ n` converges and `f` has a limit at `x0` along `E`, with the two
iterated limits equal. -/
theorem uniformLimit_interchange_limits
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompleteSpace Y]
    {E : Set X} {fseq : ℕ → E → Y} {f : E → Y} (h_unif : TendstoUniformly fseq f atTop)
    (x0 : X) (hx0 : x0 ∈ closure E) (ℓ : ℕ → Y)
    (hlim :
      ∀ n, Tendsto (fseq n)
        (Filter.comap (fun x : E => (x : X)) (𝓝 x0)) (𝓝 (ℓ n))) :
    ∃ l : Y, Tendsto ℓ atTop (𝓝 l) ∧
      Tendsto f (Filter.comap (fun x : E => (x : X)) (𝓝 x0)) (𝓝 l) := by
  exact h_unif.exists_tendsto_of_tendsto (mem_closure_iff_comap_neBot.1 hx0) ℓ hlim

/- Helper for Proposition 3.3.4: uniform convergence with the distance order reversed.
By dist_comm its forward implication gives dist (fseq n x) (f x) < ε. -/
#check (Metric.tendstoUniformly_iff :
  ∀ {X Y : Type*} [MetricSpace Y] {fseq : ℕ → X → Y} {f : X → Y},
    TendstoUniformly fseq f atTop ↔
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ x : X, dist (f x) (fseq n x) < ε)

/- Helper for Proposition 3.3.4: a 5-point triangle inequality chain.
Take n = 4 and u 0 = a, u 1 = b, u 2 = c, u 3 = d, u 4 = e.
The resulting bound is dist a e ≤ dist a b + dist b c + dist c d + dist d e. -/
#check (dist_le_range_sum_dist :
  ∀ {Y : Type*} [MetricSpace Y] (u : ℕ → Y) (n : ℕ),
    dist (u 0) (u n) ≤ ∑ i ∈ Finset.range n, dist (u i) (u (i + 1)))

/-- Proposition 3.3.4: Let `(X, d_X)` and `(Y, d_Y)` be metric spaces. Let `f^{(n)} : X → Y` be
continuous for each `n`, and suppose `f^{(n)} → f : X → Y` uniformly on `X`. If `(x^{(n)})` is a
sequence in `X` with `x^{(n)} → x`, then `f^{(n)}(x^{(n)}) → f(x)` in `Y`. -/
theorem uniformLimit_eval_tendsto
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {fseq : ℕ → X → Y} {f : X → Y} (h_unif : TendstoUniformly fseq f atTop)
    (hcont : ∀ n, Continuous (fseq n))
    {xseq : ℕ → X} {x : X} (hx : Tendsto xseq atTop (𝓝 x)) :
    Tendsto (fun n => fseq n (xseq n)) atTop (𝓝 (f x)) := by
  exact h_unif.tendsto_comp_of_continuous hcont hx

/-- Definition 3.4: A function `f : X → Y` between metric spaces is bounded if its image lies in
some ball, i.e., there exist `y0 ∈ Y` and `R > 0` such that `dist (f x) y0 < R` for all `x ∈ X`. -/
def IsBoundedFunction
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) : Prop :=
  ∃ y0 : Y, ∃ R : ℝ, 0 < R ∧ ∀ x : X, dist (f x) y0 < R

/-- Helper for Proposition 3.3.5: boundedness is stable under a uniform perturbation. -/
lemma helperForProp_3_3_5_isBounded_of_uniform_dist_lt
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f g : X → Y} {ε : ℝ} (hε : 0 < ε)
    (hbounded : IsBoundedFunction g) (hfg : ∀ x, dist (f x) (g x) < ε) :
    IsBoundedFunction f := by
  apply (BoundedFunction.mem_space_iff_exists_pos f).1
  exact BoundedFunction.mem_space_of_dist_le
    ((BoundedFunction.mem_space_iff_exists_pos g).2 hbounded) (fun x => (hfg x).le)

/-- Proposition 3.3.5: [Uniform limits preserve boundedness] Let `(X, d_X)` and `(Y, d_Y)` be
metric spaces. Let `f^{(n)} : X → Y` converge uniformly to `f : X → Y`. If each `f^{(n)}` is
bounded on `X`, then `f` is bounded on `X`. -/
theorem uniformLimit_bounded
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {fseq : ℕ → X → Y} {f : X → Y} (h_unif : TendstoUniformly fseq f atTop)
    (hbounded : ∀ n, IsBoundedFunction (fseq n)) :
    IsBoundedFunction f := by
  apply (BoundedFunction.mem_space_iff_exists_pos f).1
  exact BoundedFunction.mem_space_of_tendstoUniformly h_unif
    (fun n => (BoundedFunction.mem_space_iff_exists_pos (fseq n)).2 (hbounded n))

/- Proposition 3.3.6: [Uniform limits preserve boundedness] Let `(X, d_X)` and `(Y, d_Y)` be
metric spaces. Let `f^{(n)} : X → Y` converge uniformly to `f : X → Y`. If each `f^{(n)}` is
bounded on `X`, then `f` is bounded on `X`.
The proved open-ball characterization BoundedFunction.mem_space_iff_exists_pos
identifies these hypotheses and this conclusion with IsBoundedFunction for metric X and Y. -/
#check (BoundedFunction.mem_space_of_tendstoUniformly :
  ∀ {X Y : Type*} [MetricSpace Y] {fseq : ℕ → X → Y} {f : X → Y},
    TendstoUniformly fseq f atTop →
    (∀ n, fseq n ∈ BoundedFunction.space X Y) → f ∈ BoundedFunction.space X Y)

end Section03
end Chap03
