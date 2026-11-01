module

public import Analysis2_Tao_2022.Chap03.section03
public import Mathlib.Tactic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Cauchy
public import ReasLib.MergeRecovery.PrivateAccess

@[expose] public section

section

open scoped Topology
open Filter

section Chap03
section Section03

/- Theorem 3.3.1: [Uniform limits preserve continuity I] Suppose `(X, d_X)` and `(Y, d_Y)` are
metric spaces, `f^{(n)} : X → Y` converges uniformly to `f : X → Y`, and `x0 ∈ X`. If each
`f^{(n)}` is continuous at `x0`, then `f` is continuous at `x0`. -/
lemma helperForProp_3_3_3_comap_neBot
    {X : Type*} [TopologicalSpace X] {E : Set X} {x0 : X}
    (hx0 : x0 ∈ closure E) :
    (Filter.comap (fun x : E => (x : X)) (𝓝 x0)).NeBot := by
  simpa using (mem_closure_iff_comap_neBot (s := E) (x := x0)).1 hx0

/- Helper for Proposition 3.3.3: convert a limit into an eventual distance bound. -/
lemma helperForProp_3_3_3_eventually_dist_lt_of_hlim
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {F : Filter X} {g : X → Y} {l : Y} (hlim : Tendsto g F (𝓝 l)) :
    ∀ ε > 0, {x : X | dist (g x) l < ε} ∈ F := by
  intro ε hε
  have hball : Metric.ball l ε ∈ 𝓝 l := Metric.ball_mem_nhds _ hε
  have hmem : ∀ᶠ x in F, g x ∈ Metric.ball l ε := hlim.eventually_mem hball
  have hmem' : {x : X | g x ∈ Metric.ball l ε} ∈ F := hmem
  simpa [Metric.mem_ball] using hmem'

/- Helper for Proposition 3.3.3: the sequence of limits `ℓ` is Cauchy. -/
lemma source0_helperForProp_3_3_3_tendsto_f_limit
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {E : Set X} {fseq : ℕ → E → Y} {f : E → Y} (h_unif : TendstoUniformly fseq f atTop)
    (x0 : X) (ℓ : ℕ → Y)
    (hlim :
      ∀ n, Tendsto (fseq n)
        (Filter.comap (fun x : E => (x : X)) (𝓝 x0)) (𝓝 (ℓ n)))
    {l : Y} (hl : Tendsto ℓ atTop (𝓝 l)) :
    Tendsto f (Filter.comap (fun x : E => (x : X)) (𝓝 x0)) (𝓝 l) := by
  classical
  let F : Filter E := Filter.comap (fun x : E => (x : X)) (𝓝 x0)
  have h_unif' :
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ x : E, dist (f x) (fseq n x) < ε :=
    (Metric.tendstoUniformly_iff (F := fseq) (f := f) (p := atTop)).1 h_unif
  refine (tendsto_iff_forall_eventually_mem.2 ?_)
  intro s hs
  rcases (Metric.mem_nhds_iff.1 hs) with ⟨ε, hε, hball⟩
  have hε3 : 0 < ε / 3 := by
    linarith
  have h_eventually := h_unif' (ε / 3) hε3
  rcases (Filter.eventually_atTop.1 h_eventually) with ⟨N1, hN1⟩
  have hball_l : Metric.ball l (ε / 3) ∈ 𝓝 l := Metric.ball_mem_nhds _ hε3
  have hℓ_eventually : ∀ᶠ n in atTop, ℓ n ∈ Metric.ball l (ε / 3) :=
    hl.eventually_mem hball_l
  rcases (Filter.eventually_atTop.1 hℓ_eventually) with ⟨N2, hN2⟩
  let N : ℕ := max N1 N2
  have hN1' : ∀ x : E, dist (f x) (fseq N x) < ε / 3 := by
    intro x
    exact hN1 N (le_max_left _ _) x
  have hN2' : dist (ℓ N) l < ε / 3 := by
    have hmem : ℓ N ∈ Metric.ball l (ε / 3) := hN2 N (le_max_right _ _)
    simpa [Metric.mem_ball] using hmem
  have hlimN :
      {x : E | dist (fseq N x) (ℓ N) < ε / 3} ∈ F := by
    have hlimN' : Tendsto (fseq N) F (𝓝 (ℓ N)) := by
      simpa [F] using hlim N
    exact
      helperForProp_3_3_3_eventually_dist_lt_of_hlim (F := F) (g := fseq N) (l := ℓ N)
        hlimN' (ε / 3) hε3
  have hsubset :
      {x : E | dist (fseq N x) (ℓ N) < ε / 3} ⊆ {x : E | dist (f x) l < ε} := by
    intro x hx
    have h1 : dist (f x) (fseq N x) < ε / 3 := hN1' x
    have h2 : dist (fseq N x) (ℓ N) < ε / 3 := hx
    have h3 : dist (ℓ N) l < ε / 3 := hN2'
    have htriangle :
        dist (f x) l ≤ dist (f x) (fseq N x) + dist (fseq N x) (ℓ N) + dist (ℓ N) l := by
      have h1' := dist_triangle (f x) (fseq N x) l
      have h2' := dist_triangle (fseq N x) (ℓ N) l
      linarith
    have hsum :
        dist (f x) (fseq N x) + dist (fseq N x) (ℓ N) + dist (ℓ N) l < ε := by
      linarith [h1, h2, h3]
    exact lt_of_le_of_lt htriangle hsum
  have hball_event : {x : E | dist (f x) l < ε} ∈ F :=
    Filter.mem_of_superset hlimN hsubset
  have hball_event' : {x : E | f x ∈ Metric.ball l ε} ∈ F := by
    simpa [Metric.mem_ball] using hball_event
  have hsubset_ball : {x : E | f x ∈ Metric.ball l ε} ⊆ {x : E | f x ∈ s} := by
    intro x hx
    exact hball hx
  exact Filter.mem_of_superset hball_event' hsubset_ball

/- Proposition 3.3.3: [Interchange of limits and uniform limits] Let `(X, d_X)` and `(Y, d_Y)`
be metric spaces with `Y` complete, let `E ⊆ X`, and let `f^{(n)} : E → Y` converge uniformly on
`E` to `f : E → Y`. If `x0` is an adherent point of `E` and each `f^{(n)}` has a limit at `x0`
along `E` equal to `ℓ n`, then `ℓ n` converges and `f` has a limit at `x0` along `E`, with the two
iterated limits equal. -/
lemma helperForProp_3_3_4_unif_dist_lt
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {fseq : ℕ → X → Y} {f : X → Y} (h_unif : TendstoUniformly fseq f atTop) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x : X, dist (fseq n x) (f x) < ε := by
  intro ε hε
  have h_unif' :
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ x : X, dist (f x) (fseq n x) < ε :=
    (Metric.tendstoUniformly_iff (F := fseq) (f := f) (p := atTop)).1 h_unif
  have h_eventually := h_unif' ε hε
  refine h_eventually.mono ?_
  intro n hn x
  simpa [dist_comm] using hn x

/- Helper for Proposition 3.3.4: a 5-point triangle inequality chain. -/
lemma helperForProp_3_3_4_dist_triangle5
    {Y : Type*} [MetricSpace Y] (a b c d e : Y) :
    dist a e ≤ dist a b + dist b c + dist c d + dist d e := by
  have h1 : dist a e ≤ dist a b + dist b c + dist c e := dist_triangle4 a b c e
  have h2 : dist c e ≤ dist c d + dist d e := dist_triangle c d e
  have h3 :
      dist a b + dist b c + dist c e ≤ dist a b + dist b c + dist c d + dist d e := by
    linarith
  exact le_trans h1 h3

/- Proposition 3.3.4: Let `(X, d_X)` and `(Y, d_Y)` be metric spaces. Let `f^{(n)} : X → Y` be
continuous for each `n`, and suppose `f^{(n)} → f : X → Y` uniformly on `X`. If `(x^{(n)})` is a
sequence in `X` with `x^{(n)} → x`, then `f^{(n)}(x^{(n)}) → f(x)` in `Y`. -/
theorem uniformLimit_boundedness
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {fseq : ℕ → X → Y} {f : X → Y} (h_unif : TendstoUniformly fseq f atTop)
    (hbounded : ∀ n, IsBoundedFunction (fseq n)) :
    IsBoundedFunction f :=
  uniformLimit_bounded (h_unif := h_unif) hbounded

end Section03
end Chap03
