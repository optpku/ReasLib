module


public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Completion
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.UniformSpace.Cauchy
public import Mathlib.Topology.UniformSpace.Completion
public import Mathlib.Tactic

public import ReasLib.Analysis.MetricSpace.Sequence
public import ReasLib.Analysis.MetricSpace.Completion

@[expose] public section

section Chap01
section Section04

open Filter

universe u

/- Definition 1.16 (Subsequences): Let `(X,d)` be a metric space, let `(x^(n))_{n=m}^infty` be a
sequence in `X`, and let `(n_j)` be a strictly increasing sequence of integers with `n_j >= m`
(equivalently, `m <= n_1 < n_2 < n_3 < ...`). The sequence `(x^(n_j))_{j=1}^infty` is called a
subsequence of `(x^(n))_{n=m}^infty`. -/
#check (IsSubsequenceFrom : ∀ {X : Type*} [MetricSpace X] (x : Nat -> X) (m : Nat) (y : Nat -> X),
    Prop)

/-- Lemma 1.2: Let `(X,d)` be a metric space, `(x^{(n)})` a sequence in `X`, and `x0 ∈ X`. If
`x^{(n)} → x0` as `n → ∞`, then for every strictly increasing sequence of indices `(n_j)`, the
subsequence `(x^{(n_j)})` converges to `x0`. -/
lemma tendsto_subseq_of_tendsto {X : Type*} [MetricSpace X] (x : ℕ → X) {x0 : X}
    (hx : Tendsto x atTop (nhds x0)) {n : ℕ → ℕ} (hn : StrictMono n) :
    Tendsto (fun j => x (n j)) atTop (nhds x0) := by
  simpa [Function.comp] using (hx.comp hn.tendsto_atTop)

/- Definition 1.17 (Limit point of a sequence): Let `(X,d)` be a metric space, let `m` be a
starting index, and let `(x^(n))_{n=m}^infty` be a sequence in `X`. A point `L ∈ X` is called a
limit point of `(x^(n))_{n=m}^infty` if for every `N ≥ m` and every `ε > 0` there exists an integer
`n ≥ N` such that `d(x^(n), L) ≤ ε`. -/
#check (IsLimitPointSeqFrom : ∀ {X : Type*} [MetricSpace X] (x : Nat → X) (m : Nat) (L : X),
    Prop)

/- A point is a limit point of a sequence from index `m` if every tail gets within any `ε > 0`. -/
#check (isLimitPointSeqFrom_iff : ∀ {X : Type*} [MetricSpace X] (x : Nat → X) (m : Nat) (L : X),
    IsLimitPointSeqFrom x m L ↔ ∀ N ≥ m, ∀ ε > 0, ∃ n ≥ N, dist (x n) L ≤ ε)

/- Definition 1.18 (Cauchy sequence): Let `(X,d)` be a metric space, let `m ∈ ℕ`, and let
`(x^(n))_{n=m}^∞` be a sequence in `X`. The sequence is called a Cauchy sequence if for every
`ε > 0` there exists an integer `N ≥ m` such that `d(x^(j), x^(k)) < ε` for all `j, k ≥ N`. -/
#check (IsCauchySeqFrom : ∀ {X : Type*} [MetricSpace X] (x : Nat → X) (m : Nat),
    Prop)

/- A Cauchy sequence from index `m` gives a `CauchySeq` for the shifted tail. -/
#check (isCauchySeqFrom_imp_cauchySeq_tail : ∀ {X : Type*} [MetricSpace X] (x : ℕ → X) (m : ℕ),
    IsCauchySeqFrom x m → CauchySeq (fun n => x (n + m)))

/- A `CauchySeq` of the shifted tail yields a Cauchy sequence from index `m`. -/
#check (cauchySeq_tail_imp_isCauchySeqFrom : ∀ {X : Type*} [MetricSpace X] (x : ℕ → X) (m : ℕ),
    CauchySeq (fun n => x (n + m)) → IsCauchySeqFrom x m)

/- A sequence is Cauchy from index `m` iff its shifted tail is a `CauchySeq`. -/
#check (isCauchySeqFrom_iff_cauchySeq_tail : ∀ {X : Type*} [MetricSpace X] (x : Nat → X) (m : Nat),
    IsCauchySeqFrom x m ↔ CauchySeq (fun n => x (n + m)))

/- Proposition 1.19: Let `(X,d)` be a metric space, let `(x^(n))_{n=m}^infty` be a sequence in
`X`, and let `L ∈ X`. The following statements are equivalent: (i) for every `ε > 0` and every
`N ≥ m`, there exists `n ≥ N` such that `d(x^(n), L) < ε`; (ii) there exists a strictly increasing
sequence of integers `(n_j)_{j=1}^∞` with `n_1 ≥ m` such that `d(x^(n_j), L) → 0` as `j → ∞`. -/
#check (limitPointSeqFrom_iff_subseq_tendsto : ∀ {X : Type*} [MetricSpace X] (x : ℕ → X) (m : ℕ)
    (L : X),
    (∀ ε > 0, ∀ N ≥ m, ∃ n ≥ N, dist (x n) L < ε) ↔
      ∃ n : ℕ → ℕ, StrictMono n ∧ m ≤ n 0 ∧
        Tendsto (fun j => dist (x (n j)) L) atTop (nhds 0))

/- Lemma 1.3 (Convergent sequences are Cauchy): Let `(X,d)` be a metric space and let
`(x^(n))_{n=m}^∞` be a sequence in `X` such that `x^(n) → x0 ∈ X` as `n → ∞`. Then
`(x^(n))_{n=m}^∞` is a Cauchy sequence, i.e., for every `ε > 0` there exists `N ≥ m` such that for
all `n, n' ≥ N` one has `d(x^(n), x^(n')) < ε`.
A convergent tail of a sequence is Cauchy from its starting index. -/
#check (convergentSeqFrom_isCauchy : ∀ {X : Type*} [MetricSpace X] (x : ℕ → X) (m : ℕ) {x0 : X}
    (hx : Tendsto (fun n => x (n + m)) atTop (nhds x0)),
    IsCauchySeqFrom x m)

/- Lemma 1.4: Let `(X,d)` be a metric space and let `(x^{(n)})_{n=m}^∞` be a Cauchy sequence in
`X`. Suppose there exists a subsequence `(x^{(n_j)})` and a point `x0 ∈ X` such that
`x^{(n_j)} → x0` as `j → ∞`. Then `x^{(n)} → x0` as `n → ∞`. -/
#check (tendsto_of_cauchySeqFrom_of_subseq_tendsto : ∀ {X : Type*} [MetricSpace X] (x : ℕ → X)
    (m : ℕ) {x0 : X} (hx : IsCauchySeqFrom x m) {n : ℕ → ℕ} (hn : StrictMono n)
    (hnm : ∀ j, m ≤ n j) (hsub : Tendsto (fun j => x (n j)) atTop (nhds x0)),
    Tendsto (fun k => x (k + m)) atTop (nhds x0))

/- Lemma 1.5 (Subsequence of Cauchy sequence is Cauchy): Let `(X,d)` be a metric space and let
`(x^(n))_{n=m}^∞` be a Cauchy sequence in `X`. Then every subsequence `(x^(n_j))_{j=1}^∞` of
`(x^(n))_{n=m}^∞` is also a Cauchy sequence. -/
#check (cauchySeqFrom_subseq : ∀ {X : Type*} [MetricSpace X] (x : ℕ → X) (m : ℕ) (y : ℕ → X)
    (hx : IsCauchySeqFrom x m) (hsub : IsSubsequenceFrom x m y),
    IsCauchySeqFrom y 0)

/- Definition 1.19 (Complete metric space): A metric space `(X,d)` is complete if every Cauchy
sequence converges to a point of `X`, i.e., for every Cauchy sequence there exists `x ∈ X` such
that `d(x_n, x) → 0` as `n → ∞`. -/
#check (IsCompleteMetricSpace : ∀ (X : Type*) [MetricSpace X],
    Prop)

/- The book's Cauchy-sequence definition of completeness is equivalent to `CompleteSpace`. -/
#check (isCompleteMetricSpace_iff_completeSpace : ∀ (X : Type*) [MetricSpace X],
    IsCompleteMetricSpace X ↔ CompleteSpace X)

/-- Proposition 1.20: Let `(X,d)` be a metric space and let `Y ⊆ X` be equipped with the
subspace metric `d|_{Y×Y}`. (a) If `(Y, d|_{Y×Y})` is complete, then `Y` is closed in `X`. (b) If
`(X,d)` is complete and `Y` is closed in `X`, then `(Y, d|_{Y×Y})` is complete. -/
theorem completeSpace_subtype_closed {X : Type*} [MetricSpace X] {Y : Set X} :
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
#check (limitPointSeqFrom_adherent_point : ∀ {X : Type*} [MetricSpace X] (x : ℕ → X) (m : ℕ) (L : X)
    (hL : ∀ ε > 0, ∀ N ≥ m, ∃ n ≥ N, dist (x n) L < ε),
    ∀ ε > 0, ∃ a ∈ {a | ∃ n ≥ m, a = x n}, dist a L < ε)

/-- Proposition 1.22: Let `(X,d)` be a metric space, and let `(x_n)_{n∈ℕ}` be a Cauchy sequence
in `X`. If `x_n → x` and `x_n → y` for some `x,y ∈ X`, then `x = y`. Equivalently, a Cauchy
sequence in a metric space has at most one limit. -/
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
#check (FormalLimit : ∀ (X : Type u) [MetricSpace X],
    Type u)

/- The relation identifying two formal limits when their pointwise distance tends to `0`. -/
#check (FormalLimitRel : ∀ (X : Type u) [MetricSpace X] (x y : FormalLimit X),
    Prop)

/- Helper for Proposition 1.23: reflexivity of the formal-limit relation. -/
#check (FormalLimitRel.refl : ∀ (X : Type u) [MetricSpace X] (x : FormalLimit X),
    FormalLimitRel (X := X) x x)

/- Helper for Proposition 1.23: symmetry of the formal-limit relation. -/
#check (FormalLimitRel.symm : ∀ (X : Type u) [MetricSpace X] (x y : FormalLimit X),
    FormalLimitRel (X := X) x y → FormalLimitRel (X := X) y x)

/- Helper for Proposition 1.23: transitivity of the formal-limit relation. -/
#check (FormalLimitRel.trans : ∀ (X : Type u) [MetricSpace X]
    (x y z : FormalLimit X),
    FormalLimitRel (X := X) x y → FormalLimitRel (X := X) y z →
      FormalLimitRel (X := X) x z)

/- Proposition 1.23: Let `(X,d)` be a metric space, and let `C` be the set of all Cauchy
sequences in `X`. For Cauchy sequences `(x_n)` and `(y_n)` define a relation `~` on the set of
formal limits `{LIM_{n→∞} x_n : (x_n) ∈ C}` by `LIM x_n ~ LIM y_n` iff
`lim_{n→∞} d(x_n,y_n) = 0`. Then `~` is an equivalence relation. -/
#check (formalLimitRel_equivalence : ∀ (X : Type u) [MetricSpace X],
    Equivalence (FormalLimitRel (X := X)))

/- Helper for Proposition 1.24: the setoid induced by the formal-limit relation. -/
#check (FormalLimitSetoid : ∀ (X : Type u) [MetricSpace X],
    Setoid (FormalLimit X))

/- Helper for Proposition 1.24: the completion via formal limits as a quotient of formal symbols. -/
#check (CompletionViaFormalLimits : ∀ (X : Type u) [MetricSpace X],
    Type u)

/- Helper for Proposition 1.24: the pointwise distance between two Cauchy representatives is
itself a Cauchy sequence. -/
#check (FormalLimit.cauchySeq_dist : ∀ (X : Type u) [MetricSpace X] (x y : FormalLimit X),
    CauchySeq (fun n : ℕ => dist (x.1 n) (y.1 n)))

/- Helper for Proposition 1.24: define the representative-level distance via `limUnder`. -/
#check (FormalLimit.dist : ∀ (X : Type u) [MetricSpace X]
    (x y : FormalLimit X),
    ℝ)

/-- Helper for Proposition 1.24: define the representative-level distance via `limUnder`. -/
noncomputable abbrev helperForProposition_1_24_formalLimitDist (X : Type u) [MetricSpace X]
    (x y : FormalLimit X) : ℝ :=
  FormalLimit.dist X x y

/- Helper for Proposition 1.24: the representative-level distance is the limit of pointwise
distances. -/
#check (FormalLimit.tendsto_dist : ∀ (X : Type u) [MetricSpace X]
    (x y : FormalLimit X),
    Tendsto (fun n : ℕ => dist (x.1 n) (y.1 n)) atTop
      (nhds (FormalLimit.dist (X := X) x y)))

/-- Helper for Proposition 1.24: the representative-level distance is the limit of pointwise
distances. -/
lemma helperForProposition_1_24_formalLimitDist_tendsto (X : Type u) [MetricSpace X]
    (x y : FormalLimit X) :
    Tendsto (fun n : ℕ => dist (x.1 n) (y.1 n)) atTop
      (nhds (helperForProposition_1_24_formalLimitDist (X := X) x y)) := by
  exact FormalLimit.tendsto_dist (X := X) x y

/- Helper for Proposition 1.24: the representative-level distance respects the formal-limit
equivalence relation. -/
#check (FormalLimit.dist_congr : ∀ (X : Type u) [MetricSpace X]
    (x y x' y' : FormalLimit X),
    FormalLimitRel (X := X) x x' → FormalLimitRel (X := X) y y' →
      FormalLimit.dist (X := X) x y =
        FormalLimit.dist (X := X) x' y')

/- Helper for Proposition 1.24: the distance on the formal completion, defined by limits of distances. -/
#check (completionViaFormalLimitsDist : ∀ (X : Type u) [MetricSpace X],
    CompletionViaFormalLimits X → CompletionViaFormalLimits X → ℝ)

/- Helper for Proposition 1.24: send a formal limit to the limit of its coerced sequence. -/
#check (FormalLimit.toCompletion : ∀ (X : Type u)
    [MetricSpace X] (x : FormalLimit X),
    UniformSpace.Completion X)

/- Helper for Proposition 1.24: the coerced sequence converges to its chosen completion point. -/
#check (FormalLimit.tendsto_coe_toCompletion : ∀ (X : Type u)
    [MetricSpace X] (x : FormalLimit X),
    Tendsto (fun n => (x.1 n : UniformSpace.Completion X)) atTop
      (nhds (FormalLimit.toCompletion (X := X) x)))

/- Helper for Proposition 1.24: equivalent formal limits map to the same completion point. -/
#check (FormalLimit.toCompletion_congr : ∀ (X : Type u)
    [MetricSpace X] (x y : FormalLimit X),
    FormalLimitRel (X := X) x y →
      FormalLimit.toCompletion (X := X) x =
        FormalLimit.toCompletion (X := X) y)

/- Helper for Proposition 1.24: the map from the formal completion to the uniform completion. -/
#check (CompletionViaFormalLimits.toCompletion : ∀ (X : Type u)
    [MetricSpace X],
    CompletionViaFormalLimits X → UniformSpace.Completion X)

/- Helper for Proposition 1.24: the map to the uniform completion is surjective. -/
#check (CompletionViaFormalLimits.toCompletion_surjective : ∀ (X : Type u)
    [MetricSpace X],
    Function.Surjective (CompletionViaFormalLimits.toCompletion (X := X)))

/- Helper for Proposition 1.24: the map to the uniform completion is injective. -/
#check (CompletionViaFormalLimits.toCompletion_injective : ∀ (X : Type u)
    [MetricSpace X],
    Function.Injective (CompletionViaFormalLimits.toCompletion (X := X)))

/- Helper for Proposition 1.24: the formal-limit completion is (noncanonically) equivalent to the
uniform completion. -/
#check (completionViaFormalLimits_equiv_uniformCompletion : ∀ (X : Type u) [MetricSpace X],
    Nonempty (CompletionViaFormalLimits X ≃ UniformSpace.Completion X))

/- Helper for Proposition 1.24: `dist` vanishes on identical classes. -/
#check (CompletionViaFormalLimits.dist_self : ∀ (X : Type u) [MetricSpace X],
    ∀ q : CompletionViaFormalLimits X, completionViaFormalLimitsDist X q q = 0)

/- Helper for Proposition 1.24: the formal-limit distance is symmetric. -/
#check (CompletionViaFormalLimits.dist_comm : ∀ (X : Type u) [MetricSpace X],
    ∀ qx qy : CompletionViaFormalLimits X,
      completionViaFormalLimitsDist X qx qy = completionViaFormalLimitsDist X qy qx)

/- Helper for Proposition 1.24: the formal-limit distance satisfies the triangle inequality. -/
#check (CompletionViaFormalLimits.dist_triangle : ∀ (X : Type u) [MetricSpace X],
    ∀ qx qy qz : CompletionViaFormalLimits X,
      completionViaFormalLimitsDist X qx qz ≤
        completionViaFormalLimitsDist X qx qy + completionViaFormalLimitsDist X qy qz)

/- Helper for Proposition 1.24: distance zero gives equality in the quotient. -/
#check (CompletionViaFormalLimits.eq_of_dist_eq_zero : ∀ (X : Type u) [MetricSpace X],
    ∀ {qx qy : CompletionViaFormalLimits X},
      completionViaFormalLimitsDist X qx qy = 0 → qx = qy)

/- Helper for Proposition 1.24: the pseudo-metric structure on the formal completion. -/
#check (CompletionViaFormalLimits.pseudoMetricSpace : ∀ (X : Type u)
    [MetricSpace X],
    PseudoMetricSpace (CompletionViaFormalLimits X))

/- Helper for Proposition 1.24: the formal-limit completion carries a metric-space structure. -/
#check (CompletionViaFormalLimits.metricSpace : ∀ (X : Type u) [MetricSpace X],
    MetricSpace (CompletionViaFormalLimits X))

/- Proposition 1.24: Let `(X,d)` be a metric space. Define `X̄` as the set of equivalence classes
of Cauchy sequences in `X`, where two Cauchy sequences `(x_n)` and `(y_n)` are equivalent if
`d(x_n,y_n) → 0` as `n → ∞`. For classes `[(x_n)], [(y_n)] ∈ X̄`, define
`d_{X̄}([(x_n)],[(y_n)]) := lim_{n→∞} d(x_n,y_n)`. Then `d_{X̄}` is well-defined and
`(X̄, d_{X̄})` is a metric space. -/
#check (completionViaFormalLimitsDist_wellDefined_and_metricSpace : ∀ (X : Type u) [MetricSpace X],
    (∀ x y x' y' : FormalLimit X,
      FormalLimitRel (X := X) x x' → FormalLimitRel (X := X) y y' →
        completionViaFormalLimitsDist X
            (Quotient.mk (FormalLimitSetoid (X := X)) x)
            (Quotient.mk (FormalLimitSetoid (X := X)) y) =
          completionViaFormalLimitsDist X
            (Quotient.mk (FormalLimitSetoid (X := X)) x')
            (Quotient.mk (FormalLimitSetoid (X := X)) y')) ∧
    Nonempty (MetricSpace (CompletionViaFormalLimits X)))

/- Helper for Proposition 1.24: the formal-limit distance does not depend on the chosen Cauchy
representatives. -/
#check (completionViaFormalLimitsDist_wellDefined : ∀ (X : Type u) [MetricSpace X],
    ∀ x y x' y' : FormalLimit X,
      FormalLimitRel (X := X) x x' → FormalLimitRel (X := X) y y' →
        completionViaFormalLimitsDist X
            (Quotient.mk (FormalLimitSetoid (X := X)) x)
            (Quotient.mk (FormalLimitSetoid (X := X)) y) =
          completionViaFormalLimitsDist X
            (Quotient.mk (FormalLimitSetoid (X := X)) x')
            (Quotient.mk (FormalLimitSetoid (X := X)) y'))

/- Helper for Proposition 1.24: the formal-limit completion carries a metric-space structure via
the formal-limit distance. -/
#check (completionViaFormalLimitsMetricSpace : ∀ (X : Type u) [MetricSpace X],
    MetricSpace (CompletionViaFormalLimits X))

/- Helper for Theorem 1.4: choose representatives for a sequence in the quotient. -/
#check (CompletionViaFormalLimits.exists_representatives : ∀ (X : Type u) [MetricSpace X]
    (u : ℕ → CompletionViaFormalLimits X),
    ∃ x : ℕ → FormalLimit X,
      ∀ n, u n = Quotient.mk (FormalLimitSetoid (X := X)) (x n))

/-- Helper for Theorem 1.4: choose representatives for a sequence in the quotient. -/
lemma helperForTheorem_1_4_chooseRepresentatives (X : Type u) [MetricSpace X]
    (u : ℕ → CompletionViaFormalLimits X) :
    ∃ x : ℕ → FormalLimit X,
      ∀ n, u n = Quotient.mk (FormalLimitSetoid (X := X)) (x n) := by
  exact CompletionViaFormalLimits.exists_representatives (X := X) u

/- Helper for Theorem 1.4: a formal limit is equivalent to any strictly monotone reindexing. -/
#check (FormalLimitRel.reindex : ∀ (X : Type u) [MetricSpace X]
    (z : FormalLimit X) {m : ℕ → ℕ} (hm : StrictMono m),
    FormalLimitRel (X := X) z
      ⟨fun n => z.1 (m n), z.2.comp_tendsto hm.tendsto_atTop⟩)

/- Helper for Theorem 1.4: if the formal-limit distance is below `r`, then pointwise distances are eventually below `r`. -/
#check (FormalLimit.eventually_dist_lt : ∀ (X : Type u) [MetricSpace X]
    {x y : FormalLimit X} {r : ℝ}
    (h : FormalLimit.dist (X := X) x y < r),
    ∃ N, ∀ n ≥ N, dist (x.1 n) (y.1 n) < r)

/-- Helper for Theorem 1.4: powers of `1/2` are eventually below any positive threshold. -/
lemma helperForTheorem_1_4_pow_eventually_lt (ε : ℝ) (hε : 0 < ε) :
    ∃ N, ∀ n ≥ N, (1 / 2 : ℝ) ^ (n + 2) < ε := by
  have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 2)) atTop (nhds (0 : ℝ)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one one_half_pos.le one_half_lt_one).comp
      (tendsto_add_atTop_nat 2)
  exact eventually_atTop.1 (hpow.eventually_lt_const hε)

/-- Helper for Theorem 1.4: extract a geometric subsequence of a Cauchy sequence in the completion. -/
lemma helperForTheorem_1_4_cauchySeq_subseq_geometric (X : Type u) [MetricSpace X]
    (u : ℕ → CompletionViaFormalLimits X) (hu : CauchySeq u) :
    ∃ m : ℕ → ℕ, StrictMono m ∧
      ∀ n, dist (u (m n)) (u (m (n + 1))) < (1 / 2 : ℝ) ^ (n + 2) := by
  obtain ⟨m, hm, hbound⟩ := Metric.exists_subseq_bounded_of_cauchySeq u hu
    (fun n => (1 / 2 : ℝ) ^ (n + 2)) (fun n => pow_pos one_half_pos (n + 2))
  refine ⟨m, hm, fun n => ?_⟩
  simpa only [dist_comm] using hbound n (m (n + 1)) (hm.monotone (Nat.le_succ n))

/- Helper for Theorem 1.4: build a monotone diagonal index with pointwise control. -/
#check (CompletionViaFormalLimits.exists_diagonal_index : ∀ (X : Type u) [MetricSpace X]
    {u : ℕ → CompletionViaFormalLimits X} {m : ℕ → ℕ}
    {x : ℕ → FormalLimit X}
    (hx : ∀ n, u (m n) = Quotient.mk (FormalLimitSetoid (X := X)) (x n))
    (hsmall : ∀ n, dist (u (m n)) (u (m (n + 1))) < (1 / 2 : ℝ) ^ (n + 2)),
    ∃ k : ℕ → ℕ, Monotone k ∧
      (∀ n, ∀ j ≥ k n, dist ((x n).1 j) ((x (n + 1)).1 j) < (1 / 2 : ℝ) ^ (n + 2)) ∧
      (∀ n, ∀ j ≥ k n,
        dist ((x (n + 1)).1 (k n)) ((x (n + 1)).1 j) < (1 / 2 : ℝ) ^ (n + 2)))

/-- Helper for Theorem 1.4: build a monotone diagonal index with pointwise control. -/
lemma helperForTheorem_1_4_diagonal_index (X : Type u) [MetricSpace X]
    {u : ℕ → CompletionViaFormalLimits X} {m : ℕ → ℕ}
    {x : ℕ → FormalLimit X}
    (hx : ∀ n, u (m n) = Quotient.mk (FormalLimitSetoid (X := X)) (x n))
    (hsmall : ∀ n, dist (u (m n)) (u (m (n + 1))) < (1 / 2 : ℝ) ^ (n + 2)) :
    ∃ k : ℕ → ℕ, Monotone k ∧
      (∀ n, ∀ j ≥ k n, dist ((x n).1 j) ((x (n + 1)).1 j) < (1 / 2 : ℝ) ^ (n + 2)) ∧
      (∀ n, ∀ j ≥ k n,
        dist ((x (n + 1)).1 (k n)) ((x (n + 1)).1 j) < (1 / 2 : ℝ) ^ (n + 2)) := by
  exact CompletionViaFormalLimits.exists_diagonal_index (X := X) hx hsmall

/- Helper for Theorem 1.4: the diagonal sequence is Cauchy. -/
#check (FormalLimit.cauchySeq_diagonal : ∀ (X : Type u) [MetricSpace X]
    {x : ℕ → FormalLimit X} {k : ℕ → ℕ} (hkmono : Monotone k)
    (hA : ∀ n, ∀ j ≥ k n,
      dist ((x n).1 j) ((x (n + 1)).1 j) < (1 / 2 : ℝ) ^ (n + 2))
    (hB : ∀ n, ∀ j ≥ k n,
      dist ((x (n + 1)).1 (k n)) ((x (n + 1)).1 j) < (1 / 2 : ℝ) ^ (n + 2)),
    CauchySeq (fun n => (x n).1 (k n)))

/-- Helper for Theorem 1.4: the diagonal sequence is Cauchy. -/
lemma helperForTheorem_1_4_diagonal_cauchy (X : Type u) [MetricSpace X]
    {x : ℕ → FormalLimit X} {k : ℕ → ℕ} (hkmono : Monotone k)
    (hA : ∀ n, ∀ j ≥ k n,
      dist ((x n).1 j) ((x (n + 1)).1 j) < (1 / 2 : ℝ) ^ (n + 2))
    (hB : ∀ n, ∀ j ≥ k n,
      dist ((x (n + 1)).1 (k n)) ((x (n + 1)).1 j) < (1 / 2 : ℝ) ^ (n + 2)) :
    CauchySeq (fun n => (x n).1 (k n)) := by
  exact FormalLimit.cauchySeq_diagonal (X := X) hkmono hA hB

/-- Helper for Theorem 1.4: a Cauchy sequence with a convergent subsequence converges. -/
lemma helperForTheorem_1_4_tendsto_of_cauchy_of_subseq {X : Type u} [MetricSpace X]
    {u : ℕ → X} (hu : CauchySeq u) {m : ℕ → ℕ} (hm : StrictMono m) {a : X}
    (hsub : Tendsto (fun n => u (m n)) atTop (nhds a)) :
    Tendsto u atTop (nhds a) := by
  exact tendsto_nhds_of_cauchySeq_of_subseq hu hm.tendsto_atTop hsub

end Section04
end Chap01
end
