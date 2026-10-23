module

public import ReasLib.Analysis.Real.FiniteSum
public import ReasLib.Analysis.MetricSpace.Axioms
public import ReasLib.Analysis.MetricSpace.Sequence
public import ReasLib.Analysis.MetricSpace.Discrete
public import ReasLib.Analysis.Normed.Lp.PiLp
public import ReasLib.Analysis.Real.UnitInterval
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

section Chap01
section Section01

section
variable (n : ℕ) (a b : Fin n → ℝ)

/- Helper for Theorem 1.2: squared form of the triangle inequality. -/
#check (Real.sum_add_sq_le_rhs_sq Finset.univ a b :
    Finset.univ.sum (fun i : Fin n => (a i + b i) ^ (2 : ℕ)) ≤
      (Real.sqrt (Finset.univ.sum (fun i : Fin n => (a i) ^ (2 : ℕ))) +
        Real.sqrt (Finset.univ.sum (fun i : Fin n => (b i) ^ (2 : ℕ)))) ^ (2 : ℕ))

end

section
variable (n : ℕ) (a b : Fin n → ℝ)

/- Theorem 1.1: the upper bound for the Cauchy--Schwarz sum. -/
#check (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ a b :
    Finset.univ.sum (fun i : Fin n => a i * b i) ≤
      Real.sqrt (Finset.univ.sum (fun i : Fin n => (a i) ^ (2 : ℕ))) *
        Real.sqrt (Finset.univ.sum (fun i : Fin n => (b i) ^ (2 : ℕ))))

/- Theorem 1.1: the lower bound for the Cauchy--Schwarz sum. -/
#check (Real.neg_sqrt_mul_sqrt_le_sum_mul Finset.univ a b :
    -(Real.sqrt (Finset.univ.sum (fun i : Fin n => (a i) ^ (2 : ℕ))) *
        Real.sqrt (Finset.univ.sum (fun i : Fin n => (b i) ^ (2 : ℕ)))) ≤
      Finset.univ.sum (fun i : Fin n => a i * b i))

/- Theorem 1.1: absolute-value form of the finite Cauchy--Schwarz inequality. -/
#check (Real.abs_sum_mul_le_sqrt_mul_sqrt Finset.univ a b :
    |Finset.univ.sum (fun i : Fin n => a i * b i)| ≤
      Real.sqrt (Finset.univ.sum (fun i : Fin n => (a i) ^ (2 : ℕ))) *
        Real.sqrt (Finset.univ.sum (fun i : Fin n => (b i) ^ (2 : ℕ))))

/- Helper for Theorem 1.2: expand the sum of squares of `a i + b i`. -/
#check (Real.sum_add_sq Finset.univ a b :
    Finset.univ.sum (fun i : Fin n => (a i + b i) ^ (2 : ℕ)) =
      Finset.univ.sum (fun i : Fin n => (a i) ^ (2 : ℕ)) +
        Finset.univ.sum (fun i : Fin n => (b i) ^ (2 : ℕ)) +
        2 * Finset.univ.sum (fun i : Fin n => a i * b i))

end

section
variable (n : ℕ) (hn : 1 ≤ n) (a b : Fin n → ℝ)

/- Theorem 1.1 (Cauchy--Schwarz inequality): let `n ≥ 1` and `a b : Fin n → ℝ`. Then
`|∑ i, a i * b i| ≤ (∑ i, (a i)^2)^{1/2} * (∑ i, (b i)^2)^{1/2}`. -/
#check (Real.abs_sum_mul_le_sqrt_mul_sqrt Finset.univ a b :
    |Finset.univ.sum (fun i : Fin n => a i * b i)| ≤
      Real.sqrt (Finset.univ.sum (fun i : Fin n => (a i) ^ (2 : ℕ))) *
        Real.sqrt (Finset.univ.sum (fun i : Fin n => (b i) ^ (2 : ℕ))))

end

section
variable (n : ℕ) (hn : 1 ≤ n) (a b : Fin n → ℝ)

/- Theorem 1.2 (Triangle inequality in `ℝ^n` for the Euclidean norm): let `n ≥ 1` and
`a b : Fin n → ℝ`. Then
`(∑ i, (a i + b i)^2)^{1/2} ≤ (∑ i, (a i)^2)^{1/2} + (∑ i, (b i)^2)^{1/2}`. -/
#check (Real.sqrt_sum_add_sq_le Finset.univ a b :
    Real.sqrt (Finset.univ.sum (fun i : Fin n => (a i + b i) ^ (2 : ℕ))) ≤
      Real.sqrt (Finset.univ.sum (fun i : Fin n => (a i) ^ (2 : ℕ))) +
        Real.sqrt (Finset.univ.sum (fun i : Fin n => (b i) ^ (2 : ℕ))))

end

section
variable {X : Type*} {d : X → X → ℝ}
    (hself : ∀ x, d x x = 0) (himp : ∀ x y, d x y = 0 → x = y)

/- If `d x x = 0` and `d x y = 0 → x = y`, then `d x y = 0 ↔ x = y`. -/
#check (MetricAxioms.zero_iff.mp ⟨hself, himp⟩ :
    ∀ x y, d x y = 0 ↔ x = y)

end

section
variable {X : Type*} {d : X → X → ℝ}
    (hiff : ∀ x y, d x y = 0 ↔ x = y)

/- From `d x y = 0 ↔ x = y` we get `d x x = 0`. -/
#check ((MetricAxioms.zero_iff.mpr hiff).1 :
    ∀ x, d x x = 0)

end

section
variable {X : Type*} {d : X → X → ℝ}
    (hiff : ∀ x y, d x y = 0 ↔ x = y)

/- From `d x y = 0 ↔ x = y` we get `d x y = 0 → x = y`. -/
#check ((MetricAxioms.zero_iff.mpr hiff).2 :
    ∀ x y, d x y = 0 → x = y)

end

section
variable (x y : ℝ)

/- The real distance equals the absolute value of the difference. -/
#check (Real.dist_eq x y :
    dist x y = |x - y|)

end

section
variable (x y : ℝ)

/- The absolute value of a difference equals the real distance. -/
#check ((Real.dist_eq x y).symm :
    |x - y| = dist x y)

end

section
variable (x y : ℝ)

/- The standard metric agrees with `realDist` on `ℝ`. -/
#check ((Real.dist_eq x y).symm :
    |x - y| = dist x y)

end

/- The standard metric on `ℝ` satisfies `TaoMetricAxioms`. -/
#check (MetricAxioms.dist : MetricAxioms (fun x y : ℝ => |x - y|))

/- Definition 1.1 (Convergence of a real sequence from index `m`). -/
#check (RealSeqConvergesFrom : (ℕ → ℝ) → ℕ → ℝ → Prop)
section
variable (x : ℕ → ℝ) (m : ℕ) (x0 : ℝ)
#check (Iff.rfl : RealSeqConvergesFrom x m x0 ↔
    ∀ ε > 0, ∃ N ≥ m, ∀ n ≥ N, |x0 - x n| ≤ ε)
end

/- Definition 1.2: the distance function on `ℝ`. -/
#check (Real.dist_eq : ∀ x y : ℝ, dist x y = |x - y|)

/- Lemma 1.1: a real sequence starting at `m` converges to `x` iff
`lim_{n→∞} d(x_n,x)=0`, where `d(a,b)=|a-b|` is the usual metric on `ℝ`. -/
#check (RealSeqConvergesFrom.dist_iff : ∀ (m : Nat) (x : Nat → Real) (x0 : Real),
    RealSeqConvergesFrom x m x0 ↔
      RealSeqConvergesFrom (fun n => dist (x n) x0) m 0)

/- Definition 1.3 (Metric space): a metric satisfies the usual axioms. -/
#check (MetricAxioms : {X : Type*} → (X → X → ℝ) → Prop)
#check (MetricAxioms.eq_zero_iff : ∀ {X : Type*} {d : X → X → ℝ},
    MetricAxioms d → ∀ x y, d x y = 0 ↔ x = y)
#check (MetricAxioms.comm : ∀ {X : Type*} {d : X → X → ℝ},
    MetricAxioms d → ∀ x y, d x y = d y x)
#check (MetricAxioms.triangle : ∀ {X : Type*} {d : X → X → ℝ},
    MetricAxioms d → ∀ x y z, d x z ≤ d x y + d y z)
#check (MetricAxioms.nonneg : ∀ {X : Type*} {d : X → X → ℝ},
    MetricAxioms d → ∀ x y, 0 ≤ d x y)

/- Proposition 1.1: the standard zero-distance formulations are equivalent. -/
#check (MetricAxioms.zero_iff : ∀ {X : Type*} {d : X → X → ℝ},
    ((∀ x, d x x = 0) ∧ (∀ x y, d x y = 0 → x = y)) ↔
      (∀ x y, d x y = 0 ↔ x = y))

/- The distance of a metric space satisfies `TaoMetricAxioms`. -/
#check (MetricAxioms.dist : ∀ {X : Type*} [MetricSpace X],
    MetricAxioms (fun x y : X => dist x y))

/- The real distance satisfies `TaoMetricAxioms`. -/
#check (MetricAxioms.dist : MetricAxioms (fun x y : ℝ => dist x y))

/- A metric satisfies `d x x = 0`. -/
#check (MetricAxioms.self : ∀ {X : Type*} {d : X → X → ℝ} (h : MetricAxioms d) (x : X),
    d x x = 0)

/- Definition 1.4 (Standard metric on `ℝ`). -/
#check (Real.dist_eq : ∀ x y : ℝ, dist x y = |x - y|)

section
variable {X : Type*} [MetricSpace X] (Y : Set X)

/- Definition 1.5: for a metric space `(X, d)` and `Y ⊆ X`, the induced metric on `Y`
is the restriction of the ambient distance. -/
#check (Subtype.dist_eq : ∀ x y : Subtype Y, dist x y = dist (x : X) (y : X))

/- The metric space structure on a subset induced by the ambient metric. -/
#check (Subtype.metricSpace : MetricSpace (Subtype Y))

end

/- Definition 1.6: the Euclidean (ℓ²) distance is the square root of the sum of squared coordinate differences. -/
#check (EuclideanSpace.dist_eq : ∀ {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)),
    dist x y = Real.sqrt (∑ i, |x i - y i| ^ 2))

/- Definition 1.7: for `n ≥ 1`, the taxicab (ℓ^1) metric on `ℝ^n` is
`d_{ℓ^1}(x,y) = ∑ i, |x i - y i|`, where `x = (x_1, ..., x_n)` and
`y = (y_1, ..., y_n)`. -/
#check (taxicabMetric_eq_sum_abs_sub : ∀ (n : ℕ) (x y : Fin n → ℝ),
    taxicabMetric n x y = ∑ i, |x i - y i|)

/- The ℓ^2 distance on `ℝ^n` given by `sqrt (∑ i, |x i - y i|^2)`. -/
#check (l2Distance_eq_sqrt_sum_sq : ∀ (n : ℕ) (x y : Fin n → ℝ),
    l2Distance n x y = Real.sqrt (∑ i, |x i - y i| ^ 2))

/- Definition 1.8: for `n ≥ 1`, the sup norm (ℓ^∞) metric on `ℝ^n` is
`d_{ℓ^∞}(x,y) = sup { |x i - y i| : 1 ≤ i ≤ n }`, where `x = (x_1, ..., x_n)` and
`y = (y_1, ..., y_n)`. -/
#check (supNormMetric_eq_sSup_range : ∀ (n : ℕ) (x y : Fin n → ℝ),
    supNormMetric n x y = sSup (Set.range (fun i => |x i - y i|)))

section
variable (n : ℕ) (x y : Fin n → ℝ)

/- Proposition 1.2: the sum of squares of `|x i - y i|` is bounded by the square of the sum. -/
#check (Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i : Fin n => |x i - y i|) (fun i _ => abs_nonneg (x i - y i)) :
    (Finset.univ.sum (fun i => |x i - y i| ^ (2 : ℕ))) ≤
      (Finset.univ.sum (fun i => |x i - y i|)) ^ (2 : ℕ))

end

/- Proposition 1.2: the ℓ² distance is bounded above by the ℓ¹ distance. -/
#check (l2Distance_le_taxicabMetric : ∀ (n : ℕ) (x y : Fin n → ℝ),
    l2Distance n x y ≤ taxicabMetric n x y)

/- Proposition 1.2: the ℓ¹ distance is bounded by `√n` times the ℓ² distance. -/
#check (taxicabMetric_le_sqrt_n_mul_l2Distance : ∀ (n : ℕ) (x y : Fin n → ℝ),
    taxicabMetric n x y ≤ Real.sqrt (n : ℝ) * l2Distance n x y)

section
variable (n : ℕ) (hn : 1 ≤ n) (x y : Fin n → ℝ)

/- Proposition 1.2: Let `n ≥ 1` and `x,y ∈ ℝ^n`. Define
`d_{ℓ^1}(x,y) = ∑ i, |x i - y i|` and
`d_{ℓ^2}(x,y) = (∑ i, |x i - y i|^2)^{1/2}`. Then
`d_{ℓ^2}(x,y) ≤ d_{ℓ^1}(x,y) ≤ √n * d_{ℓ^2}(x,y)`. -/
#check (l2Distance_le_l1Distance_le_sqrt_n_l2Distance n hn x y :
    l2Distance n x y ≤ taxicabMetric n x y ∧
      taxicabMetric n x y ≤ Real.sqrt (n : ℝ) * l2Distance n x y)

end

section
variable (n : ℕ) (hn : 1 ≤ n) (x y : Fin n → ℝ)

/- Proposition 1.3: the range of coordinate differences is nonempty when `n ≥ 1`. -/
#check (Set.range_nonempty_iff_nonempty.mpr ⟨(⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hn⟩ : Fin n)⟩ :
    (Set.range (fun i : Fin n => |x i - y i|)).Nonempty)

end

section
variable (n : ℕ) (x y : Fin n → ℝ)

/- Proposition 1.3: the range of coordinate differences is bounded above. -/
#check ((Set.finite_range (fun i : Fin n => |x i - y i|)).bddAbove :
    BddAbove (Set.range (fun i : Fin n => |x i - y i|)))

end

/- Proposition 1.3: each coordinate difference is bounded by the sup norm metric. -/
#check (abs_sub_le_supNormMetric : ∀ (n : ℕ) (x y : Fin n → ℝ),
    ∀ i : Fin n, |x i - y i| ≤ supNormMetric n x y)

/- Proposition 1.3: the sup norm metric is nonnegative. -/
#check (supNormMetric_nonneg : ∀ (n : ℕ) (hn : 1 ≤ n) (x y : Fin n → ℝ),
    0 ≤ supNormMetric n x y)

/- Proposition 1.3: each coordinate difference is bounded by the ℓ² distance. -/
#check (abs_sub_le_l2Distance : ∀ (n : ℕ) (x y : Fin n → ℝ),
    ∀ i : Fin n, |x i - y i| ≤ l2Distance n x y)

/- Proposition 1.3: the ℓ² distance is bounded by `√n` times the sup norm metric. -/
#check (l2Distance_le_sqrt_n_mul_supNormMetric : ∀ (n : ℕ) (hn : 1 ≤ n) (x y : Fin n → ℝ),
    l2Distance n x y ≤ Real.sqrt (n : ℝ) * supNormMetric n x y)

section
variable (n : ℕ) (hn : 1 ≤ n) (x y : Fin n → ℝ)

/- Proposition 1.3: Let `n ≥ 1`. For all `x,y ∈ ℝ^n`, the metrics
`d_{ℓ^∞}` and `d_{ℓ^2}` satisfy `(1/√n) d_{ℓ^2}(x,y) ≤ d_{ℓ^∞}(x,y) ≤ d_{ℓ^2}(x,y)`.
Equivalently, for all `v ∈ ℝ^n`, `(1/√n) ‖v‖_2 ≤ ‖v‖_∞ ≤ ‖v‖_2`. -/
#check (one_div_sqrt_n_l2Distance_le_supNormMetric_le_l2Distance n hn x y :
    (1 / Real.sqrt (n : ℝ)) * l2Distance n x y ≤ supNormMetric n x y ∧
      supNormMetric n x y ≤ l2Distance n x y)

end

/- Definition 1.9 (Convergence of sequences in metric spaces): integer-indexed convergence from a specified starting index. -/
#check (MetricSeqConvergesFrom : {X : Type*} → [MetricSpace X] → (ℤ → X) → ℤ → X → Prop)
section
variable {X : Type*} [MetricSpace X] (x : ℤ → X) (m : ℤ) (x0 : X)
#check (Iff.rfl : MetricSeqConvergesFrom x m x0 ↔
    ∀ ε > 0, ∃ N ≥ m, ∀ n ≥ N, dist (x n) x0 ≤ ε)
end

/- Proposition 1.4: if a sequence in a metric space converges to `x0` from index `m`,
then any tail starting at `m' ≥ m` also converges to `x0`. -/
#check (MetricSeqConvergesFrom.tail : ∀ {X : Type*} [MetricSpace X]
    (x : ℤ → X) (m : ℤ) (x0 : X),
    MetricSeqConvergesFrom x m x0 → ∀ m' ≥ m, MetricSeqConvergesFrom x m' x0)

/- Convergence from index `m` with respect to a specified distance function. -/
#check (SeqConvergesFromWith : {X : Type*} → (X → X → ℝ) → (ℕ → X) → ℕ → X → Prop)
section
variable {X : Type*} (d : X → X → ℝ) (x : ℕ → X) (m : ℕ) (x0 : X)
#check (Iff.rfl : SeqConvergesFromWith d x m x0 ↔
    ∀ ε > 0, ∃ N ≥ m, ∀ n ≥ N, d (x n) x0 ≤ ε)
end

/- Proposition 1.5: transfer convergence when one distance is pointwise bounded by another. -/
#check (seqConvergesFromWith_of_le : ∀ {X : Type*} {d1 d2 : X → X → ℝ}
    {x : ℕ → X} {m : ℕ} {x0 : X} (h : ∀ u v, d1 u v ≤ d2 u v),
    SeqConvergesFromWith d2 x m x0 → SeqConvergesFromWith d1 x m x0)

/- Proposition 1.5: transfer convergence under a pointwise bound by a positive multiple. -/
#check (seqConvergesFromWith_of_le_mul : ∀ {X : Type*} {d1 d2 : X → X → ℝ}
    {x : ℕ → X} {m : ℕ} {x0 : X} {C : ℝ} (hC : 0 < C)
    (h : ∀ u v, d1 u v ≤ C * d2 u v),
    SeqConvergesFromWith d2 x m x0 → SeqConvergesFromWith d1 x m x0)

section
variable (n : ℕ) (m : ℕ) {P : Fin n → ℕ → Prop}

/- Proposition 1.5: a uniform index for finitely many coordinate bounds.
The finite-eventuality equivalence combines the hypotheses
`∀ j : Fin n, ∃ Nj ≥ m, ∀ k ≥ Nj, P j k` into eventual simultaneous bounds.
Intersect with `Filter.eventually_ge_atTop m` before applying
`Filter.eventually_atTop` to recover `∃ N ≥ m, ∀ k ≥ N, ∀ j, P j k`.
This also handles `Fin 0`, since the eventual lower-bound predicate still
ensures `N ≥ m` when there are no coordinate conditions. -/
#check (Filter.eventually_all :
    (∀ᶠ k : ℕ in Filter.atTop, ∀ j : Fin n, P j k) ↔
      ∀ j : Fin n, ∀ᶠ k : ℕ in Filter.atTop, P j k)
#check (Filter.eventually_atTop :
    (∀ᶠ k : ℕ in Filter.atTop, m ≤ k ∧ ∀ j : Fin n, P j k) ↔
      ∃ N : ℕ, ∀ k ≥ N, m ≤ k ∧ ∀ j : Fin n, P j k)

end

/- Proposition 1.5 (Equivalence of `ℓ^1`, `ℓ^2`, `ℓ^∞` convergence in `ℝ^n`):
let `n ∈ ℕ`, let `(x^{(k)})_{k=m}^∞` be a sequence in `ℝ^n` with
`x^{(k)} = (x_1^{(k)}, ..., x_n^{(k)})`, and let `x = (x_1, ..., x_n)`.
Then the following are equivalent: (a) `x^{(k)} → x` with respect to `d_{ℓ^2}`,
(b) `x^{(k)} → x` with respect to `d_{ℓ^1}`, (c) `x^{(k)} → x` with respect to
`d_{ℓ^∞}`, and (d) for every `1 ≤ j ≤ n`, the real sequence `(x_j^{(k)})_{k=m}^∞`
converges to `x_j`. -/
#check (equiv_l1_l2_linf_convergence_Rn : ∀ (n : ℕ) (m : ℕ) (x : ℕ → Fin n → ℝ) (x0 : Fin n → ℝ),
    (SeqConvergesFromWith (l2Distance n) x m x0 ↔
      SeqConvergesFromWith (taxicabMetric n) x m x0) ∧
    (SeqConvergesFromWith (taxicabMetric n) x m x0 ↔
      SeqConvergesFromWith (supNormMetric n) x m x0) ∧
    (SeqConvergesFromWith (supNormMetric n) x m x0 ↔
      ∀ j : Fin n, RealSeqConvergesFrom (fun k => x k j) m (x0 j)))

/- The discrete metric on a type: `d(a,b)=0` if `a=b` and `d(a,b)=1` otherwise. -/
#check (discreteMetric : {X : Type*} → X → X → ℝ)
#check (discreteMetric_self : ∀ {X : Type*} (a : X), discreteMetric a a = 0)
#check (discreteMetric_of_ne : ∀ {X : Type*} {a b : X}, a ≠ b → discreteMetric a b = 1)

/- Proposition 1.6: in the discrete metric, the bound `≤ 1/2` forces equality. -/
#check (discreteMetric_le_one_half_iff_eq : ∀ {X : Type*} (a b : X),
    discreteMetric (X := X) a b ≤ (1 / 2 : ℝ) ↔ a = b)

section
variable {X : Type*} (x : ℕ → X) (m : ℕ) (x0 : X)

/- Proposition 1.6: convergence in the discrete metric implies eventual equality. -/
#check ((discreteMetric_converges_iff_eventually_eq x m x0).mp :
    SeqConvergesFromWith (discreteMetric (X := X)) x m x0 →
      ∃ N ≥ m, ∀ n ≥ N, x n = x0)

end

section
variable {X : Type*} (x : ℕ → X) (m : ℕ) (x0 : X)

/- Proposition 1.6: eventual equality implies convergence in the discrete metric. -/
#check ((discreteMetric_converges_iff_eventually_eq x m x0).mpr :
    (∃ N ≥ m, ∀ n ≥ N, x n = x0) →
      SeqConvergesFromWith (discreteMetric (X := X)) x m x0)

end

/- Proposition 1.6 (Convergence in the discrete metric): a sequence converges to `x0` with
respect to the discrete metric iff it is eventually constantly equal to `x0`. -/
#check (discreteMetric_converges_iff_eventually_eq : ∀ {X : Type*}
    (x : ℕ → X) (m : ℕ) (x0 : X),
    SeqConvergesFromWith (discreteMetric (X := X)) x m x0 ↔
      ∃ N ≥ m, ∀ n ≥ N, x n = x0)

section
variable {X : Type*} [MetricSpace X]
    (x : ℕ → X) (m : ℕ) (x0 x1 : X)

/- Proposition 1.7 (Uniqueness of limits): if a sequence converges to `x0` and also to `x1`
with respect to a metric `d`, then `x0 = x1`. -/
#check (SeqConvergesFromWith.unique x m x0 x1 :
    SeqConvergesFromWith (d := dist) x m x0 →
      SeqConvergesFromWith (d := dist) x m x1 → x0 = x1)

end

section
variable {X : Type*} {d : X → X → ℝ}
    (hd : MetricAxioms d) {f : X → X} (hf : Function.Bijective f)

/- Proposition 1.8: Let `(X, d)` be a metric space and let `f : X → X` be a
bijection. Define `d'(x,y) = d (f x) (f y)`. Then `d'` is a metric on `X`. -/
#check (hd.comap f hf.1 :
    MetricAxioms (fun x y => d (f x) (f y)))

end

/- Proposition 1.9 (prop:1.9): `0` and `1` lie in the closed unit interval. -/
#check (zero_mem_Icc_zero_one_and_one_mem_Icc_zero_one :
    (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1)

/- Proposition 1.9 (prop:1.9): the map on the closed unit interval that sends
`0` to `1`, `1` to `0`, and fixes every `x ∈ (0,1)`. -/
#check (swapEndpointsOnUnitInterval_apply :
    ∀ x : {x : ℝ // x ∈ Set.Icc (0 : ℝ) 1},
      swapEndpointsOnUnitInterval x =
        if _ : (x : ℝ) = 0 then
          ⟨1, (zero_mem_Icc_zero_one_and_one_mem_Icc_zero_one).2⟩
        else if _ : (x : ℝ) = 1 then
          ⟨0, (zero_mem_Icc_zero_one_and_one_mem_Icc_zero_one).1⟩
        else x)

/- Proposition 1.9 (prop:1.9): the metric `d'(x,y)=|f(x)-f(y)|` on the closed
unit interval induced by `swapEndpointsOnUnitInterval`. -/
#check (swapEndpointsMetric_apply :
    ∀ x y : {x : ℝ // x ∈ Set.Icc (0 : ℝ) 1},
      swapEndpointsMetric x y =
        |(swapEndpointsOnUnitInterval x : ℝ) - (swapEndpointsOnUnitInterval y : ℝ)|)
#check (swapEndpointsMetric_metricAxioms : MetricAxioms swapEndpointsMetric)

/- Proposition 1.9 (prop:1.9): `1/n` lies in `[0,1]` for positive `n`. -/
#check (one_div_mem_Icc_zero_one_of_nat_pos : ∀ (n : ℕ) (hn : n ≠ 0),
    ((1 : ℝ) / (n : ℝ)) ∈ Set.Icc (0 : ℝ) 1)

end Section01
end Chap01

end
