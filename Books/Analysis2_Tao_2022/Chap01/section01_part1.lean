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

/-- Theorem 1.1: summing `(-a i) * b i` gives the negative of the sum of `a i * b i`. -/
lemma sum_neg_mul_eq_neg_sum_mul (n : ℕ) (a b : Fin n → ℝ) :
    Finset.univ.sum (fun i : Fin n => (-a i) * b i) =
      - Finset.univ.sum (fun i : Fin n => a i * b i) := by
  calc
    Finset.univ.sum (fun i : Fin n => (-a i) * b i)
        = Finset.univ.sum (fun i : Fin n => -(a i * b i)) := by
          simp [neg_mul]
    _ = - Finset.univ.sum (fun i : Fin n => a i * b i) := by
          simp

/-- Theorem 1.1: negation does not change the sum of squares. -/
lemma sum_neg_sq_eq_sum_sq (n : ℕ) (a : Fin n → ℝ) :
    Finset.univ.sum (fun i : Fin n => (-a i) ^ (2 : ℕ)) =
      Finset.univ.sum (fun i : Fin n => (a i) ^ (2 : ℕ)) := by
  refine Finset.sum_congr rfl ?_
  intro i hi
  simp

/-- Theorem 1.1: the upper bound for the Cauchy--Schwarz sum. -/
lemma cauchySchwarz_sum_mul_upper (n : ℕ) (a b : Fin n → ℝ) :
    Finset.univ.sum (fun i : Fin n => a i * b i) ≤
      Real.sqrt (Finset.univ.sum (fun i : Fin n => (a i) ^ (2 : ℕ))) *
        Real.sqrt (Finset.univ.sum (fun i : Fin n => (b i) ^ (2 : ℕ))) := by
  exact Real.sum_mul_le_sqrt_mul_sqrt Finset.univ a b

/-- Theorem 1.1: the lower bound for the Cauchy--Schwarz sum. -/
lemma cauchySchwarz_sum_mul_lower (n : ℕ) (a b : Fin n → ℝ) :
    -(Real.sqrt (Finset.univ.sum (fun i : Fin n => (a i) ^ (2 : ℕ))) *
        Real.sqrt (Finset.univ.sum (fun i : Fin n => (b i) ^ (2 : ℕ)))) ≤
      Finset.univ.sum (fun i : Fin n => a i * b i) := by
  exact Real.neg_sqrt_mul_sqrt_le_sum_mul Finset.univ a b

/-- Theorem 1.1: absolute-value form of the finite Cauchy--Schwarz inequality. -/
lemma cauchySchwarz_abs_sum_mul (n : ℕ) (a b : Fin n → ℝ) :
    |Finset.univ.sum (fun i : Fin n => a i * b i)| ≤
      Real.sqrt (Finset.univ.sum (fun i : Fin n => (a i) ^ (2 : ℕ))) *
        Real.sqrt (Finset.univ.sum (fun i : Fin n => (b i) ^ (2 : ℕ))) := by
  exact Real.abs_sum_mul_le_sqrt_mul_sqrt Finset.univ a b

/-- Helper for Theorem 1.2: expand the sum of squares of `a i + b i`. -/
lemma helperForTheorem_1_2_sum_add_sq (n : ℕ) (a b : Fin n → ℝ) :
    Finset.univ.sum (fun i : Fin n => (a i + b i) ^ (2 : ℕ)) =
      Finset.univ.sum (fun i : Fin n => (a i) ^ (2 : ℕ)) +
        Finset.univ.sum (fun i : Fin n => (b i) ^ (2 : ℕ)) +
        2 * Finset.univ.sum (fun i : Fin n => a i * b i) := by
  exact Real.sum_add_sq Finset.univ a b

/-- Helper for Theorem 1.2: squared form of the triangle inequality. -/
lemma helperForTheorem_1_2_sum_add_sq_le_rhs_sq (n : ℕ) (a b : Fin n → ℝ) :
    Finset.univ.sum (fun i : Fin n => (a i + b i) ^ (2 : ℕ)) ≤
      (Real.sqrt (Finset.univ.sum (fun i : Fin n => (a i) ^ (2 : ℕ))) +
        Real.sqrt (Finset.univ.sum (fun i : Fin n => (b i) ^ (2 : ℕ)))) ^ (2 : ℕ) := by
  have hsumA_nonneg :
      0 ≤ Finset.univ.sum (fun i : Fin n => (a i) ^ (2 : ℕ)) := by
    exact Finset.sum_nonneg (fun i hi => sq_nonneg (a i))
  have hsumB_nonneg :
      0 ≤ Finset.univ.sum (fun i : Fin n => (b i) ^ (2 : ℕ)) := by
    exact Finset.sum_nonneg (fun i hi => sq_nonneg (b i))
  have hcross :
      Finset.univ.sum (fun i : Fin n => a i * b i) ≤
        Real.sqrt (Finset.univ.sum (fun i : Fin n => (a i) ^ (2 : ℕ))) *
          Real.sqrt (Finset.univ.sum (fun i : Fin n => (b i) ^ (2 : ℕ))) :=
    cauchySchwarz_sum_mul_upper n a b
  have htwo : 0 ≤ (2 : ℝ) := by
    norm_num
  have hcross2 :
      2 * Finset.univ.sum (fun i : Fin n => a i * b i) ≤
        2 * (Real.sqrt (Finset.univ.sum (fun i : Fin n => (a i) ^ (2 : ℕ))) *
          Real.sqrt (Finset.univ.sum (fun i : Fin n => (b i) ^ (2 : ℕ)))) := by
    exact mul_le_mul_of_nonneg_left hcross htwo
  have hcross2' :
      2 * Finset.univ.sum (fun i : Fin n => a i * b i) ≤
        2 * Real.sqrt (Finset.univ.sum (fun i : Fin n => (a i) ^ (2 : ℕ))) *
          Real.sqrt (Finset.univ.sum (fun i : Fin n => (b i) ^ (2 : ℕ))) := by
    simpa [mul_assoc] using hcross2
  have hsqA :
      (Real.sqrt (Finset.univ.sum (fun i : Fin n => (a i) ^ (2 : ℕ)))) ^ (2 : ℕ) =
        Finset.univ.sum (fun i : Fin n => (a i) ^ (2 : ℕ)) := by
    simpa using (Real.sq_sqrt hsumA_nonneg)
  have hsqB :
      (Real.sqrt (Finset.univ.sum (fun i : Fin n => (b i) ^ (2 : ℕ)))) ^ (2 : ℕ) =
        Finset.univ.sum (fun i : Fin n => (b i) ^ (2 : ℕ)) := by
    simpa using (Real.sq_sqrt hsumB_nonneg)
  have hsq :
      (Real.sqrt (Finset.univ.sum (fun i : Fin n => (a i) ^ (2 : ℕ))) +
        Real.sqrt (Finset.univ.sum (fun i : Fin n => (b i) ^ (2 : ℕ)))) ^ (2 : ℕ) =
        Finset.univ.sum (fun i : Fin n => (a i) ^ (2 : ℕ)) +
          Finset.univ.sum (fun i : Fin n => (b i) ^ (2 : ℕ)) +
          2 * Real.sqrt (Finset.univ.sum (fun i : Fin n => (a i) ^ (2 : ℕ))) *
            Real.sqrt (Finset.univ.sum (fun i : Fin n => (b i) ^ (2 : ℕ))) := by
    calc
      (Real.sqrt (Finset.univ.sum (fun i : Fin n => (a i) ^ (2 : ℕ))) +
        Real.sqrt (Finset.univ.sum (fun i : Fin n => (b i) ^ (2 : ℕ)))) ^ (2 : ℕ)
          = (Real.sqrt (Finset.univ.sum (fun i : Fin n => (a i) ^ (2 : ℕ)))) ^ (2 : ℕ) +
            (Real.sqrt (Finset.univ.sum (fun i : Fin n => (b i) ^ (2 : ℕ)))) ^ (2 : ℕ) +
            2 * Real.sqrt (Finset.univ.sum (fun i : Fin n => (a i) ^ (2 : ℕ))) *
              Real.sqrt (Finset.univ.sum (fun i : Fin n => (b i) ^ (2 : ℕ))) := by
        simpa using
          (add_sq'
            (Real.sqrt (Finset.univ.sum (fun i : Fin n => (a i) ^ (2 : ℕ))))
            (Real.sqrt (Finset.univ.sum (fun i : Fin n => (b i) ^ (2 : ℕ)))))
      _ = Finset.univ.sum (fun i : Fin n => (a i) ^ (2 : ℕ)) +
          Finset.univ.sum (fun i : Fin n => (b i) ^ (2 : ℕ)) +
          2 * Real.sqrt (Finset.univ.sum (fun i : Fin n => (a i) ^ (2 : ℕ))) *
            Real.sqrt (Finset.univ.sum (fun i : Fin n => (b i) ^ (2 : ℕ))) := by
        simp [hsqA, hsqB, add_assoc]
  calc
    Finset.univ.sum (fun i : Fin n => (a i + b i) ^ (2 : ℕ))
        = Finset.univ.sum (fun i : Fin n => (a i) ^ (2 : ℕ)) +
          Finset.univ.sum (fun i : Fin n => (b i) ^ (2 : ℕ)) +
          2 * Finset.univ.sum (fun i : Fin n => a i * b i) :=
        helperForTheorem_1_2_sum_add_sq n a b
    _ ≤ Finset.univ.sum (fun i : Fin n => (a i) ^ (2 : ℕ)) +
          Finset.univ.sum (fun i : Fin n => (b i) ^ (2 : ℕ)) +
          2 * Real.sqrt (Finset.univ.sum (fun i : Fin n => (a i) ^ (2 : ℕ))) *
            Real.sqrt (Finset.univ.sum (fun i : Fin n => (b i) ^ (2 : ℕ))) := by
          have h :=
            add_le_add_left hcross2'
              (Finset.univ.sum (fun i : Fin n => (a i) ^ (2 : ℕ)) +
                Finset.univ.sum (fun i : Fin n => (b i) ^ (2 : ℕ)))
          simpa [add_assoc] using h
    _ = (Real.sqrt (Finset.univ.sum (fun i : Fin n => (a i) ^ (2 : ℕ))) +
          Real.sqrt (Finset.univ.sum (fun i : Fin n => (b i) ^ (2 : ℕ)))) ^ (2 : ℕ) := by
          simpa using hsq.symm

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

/-- Theorem 1.1 (Cauchy--Schwarz inequality): let `n ≥ 1` and `a b : Fin n → ℝ`. Then
`|∑ i, a i * b i| ≤ (∑ i, (a i)^2)^{1/2} * (∑ i, (b i)^2)^{1/2}`. -/
theorem cauchySchwarz_fin_sum_real (n : ℕ) (hn : 1 ≤ n) (a b : Fin n → ℝ) :
    |Finset.univ.sum (fun i : Fin n => a i * b i)| ≤
      Real.sqrt (Finset.univ.sum (fun i : Fin n => (a i) ^ (2 : ℕ))) *
        Real.sqrt (Finset.univ.sum (fun i : Fin n => (b i) ^ (2 : ℕ))) := by
  exact Real.abs_sum_mul_le_sqrt_mul_sqrt Finset.univ a b

/-- Theorem 1.2 (Triangle inequality in `ℝ^n` for the Euclidean norm): let `n ≥ 1` and
`a b : Fin n → ℝ`. Then
`(∑ i, (a i + b i)^2)^{1/2} ≤ (∑ i, (a i)^2)^{1/2} + (∑ i, (b i)^2)^{1/2}`. -/
theorem triangle_inequality_euclidean_norm_fin (n : ℕ) (hn : 1 ≤ n) (a b : Fin n → ℝ) :
    Real.sqrt (Finset.univ.sum (fun i : Fin n => (a i + b i) ^ (2 : ℕ))) ≤
      Real.sqrt (Finset.univ.sum (fun i : Fin n => (a i) ^ (2 : ℕ))) +
        Real.sqrt (Finset.univ.sum (fun i : Fin n => (b i) ^ (2 : ℕ))) := by
  exact Real.sqrt_sum_add_sq_le Finset.univ a b

/-- Definition 1.2: the distance function on `ℝ`. -/
abbrev realDist (x y : ℝ) : ℝ := dist x y

/-- Lemma 1.1: a real sequence starting at `m` converges to `x` iff
`lim_{n→∞} d(x_n,x)=0`, where `d(a,b)=|a-b|` is the usual metric on `ℝ`. -/
lemma realSeqConvergesFrom_iff_realDist_tendsto_zero (m : Nat) (x : Nat → Real) (x0 : Real) :
    RealSeqConvergesFrom x m x0 ↔
      RealSeqConvergesFrom (fun n => realDist (x n) x0) m 0 := by
  exact RealSeqConvergesFrom.dist_iff m x x0

/-- Definition 1.3 (Metric space): a metric satisfies the usual axioms. -/
abbrev TaoMetricAxioms {X : Type*} (d : X → X → ℝ) : Prop := MetricAxioms d

/-- If `d x x = 0` and `d x y = 0 → x = y`, then `d x y = 0 ↔ x = y`. -/
lemma eq_zero_iff_of_self_of_eq_zero_imp {X : Type*} {d : X → X → ℝ}
    (hself : ∀ x, d x x = 0) (himp : ∀ x y, d x y = 0 → x = y) :
    ∀ x y, d x y = 0 ↔ x = y := by
  exact MetricAxioms.zero_iff.mp ⟨hself, himp⟩

/-- From `d x y = 0 ↔ x = y` we get `d x x = 0`. -/
lemma self_of_eq_zero_iff {X : Type*} {d : X → X → ℝ}
    (hiff : ∀ x y, d x y = 0 ↔ x = y) : ∀ x, d x x = 0 := by
  intro x
  exact (hiff x x).2 rfl

/-- From `d x y = 0 ↔ x = y` we get `d x y = 0 → x = y`. -/
lemma eq_of_eq_zero_of_eq_zero_iff {X : Type*} {d : X → X → ℝ}
    (hiff : ∀ x y, d x y = 0 ↔ x = y) : ∀ x y, d x y = 0 → x = y := by
  intro x y hxy
  exact (hiff x y).1 hxy

/-- Proposition 1.1: the standard zero-distance formulations are equivalent. -/
lemma proposition_1_1 {X : Type*} {d : X → X → ℝ} :
    ((∀ x, d x x = 0) ∧ (∀ x y, d x y = 0 → x = y)) ↔
      (∀ x y, d x y = 0 ↔ x = y) := by
  exact MetricAxioms.zero_iff

/-- The distance of a metric space satisfies `TaoMetricAxioms`. -/
lemma metricAxioms_dist {X : Type*} [MetricSpace X] :
    TaoMetricAxioms (fun x y : X => dist x y) := by
  exact MetricAxioms.dist

/-- The real distance satisfies `TaoMetricAxioms`. -/
lemma metricAxioms_realDist : TaoMetricAxioms (fun x y : ℝ => realDist x y) := by
  exact MetricAxioms.dist

/-- A metric satisfies `d x x = 0`. -/
lemma TaoMetricAxioms.self {X : Type*} {d : X → X → ℝ} (h : TaoMetricAxioms d) (x : X) :
    d x x = 0 := by
  exact MetricAxioms.self h x

/-- The real distance equals the absolute value of the difference. -/
lemma realDist_eq_abs_sub (x y : ℝ) : realDist x y = |x - y| := by
  simpa [realDist] using (Real.dist_eq x y)

/-- The absolute value of a difference equals the real distance. -/
lemma abs_sub_eq_realDist (x y : ℝ) : |x - y| = realDist x y := by
  exact (realDist_eq_abs_sub x y).symm

/-- Definition 1.4 (Standard metric on `ℝ`). -/
def standardMetric (x y : ℝ) : ℝ := |x - y|

/-- The standard metric agrees with `realDist` on `ℝ`. -/
lemma standardMetric_eq_realDist (x y : ℝ) : standardMetric x y = realDist x y := by
  simp [standardMetric, abs_sub_eq_realDist]

/-- The standard metric on `ℝ` satisfies `TaoMetricAxioms`. -/
lemma metricAxioms_standardMetric : TaoMetricAxioms (fun x y : ℝ => standardMetric x y) := by
  simpa [standardMetric_eq_realDist] using (metricAxioms_realDist)

/-- Definition 1.5: for a metric space `(X, d)` and `Y ⊆ X`, the induced metric on `Y` is the restriction `d|_{Y×Y}` given by `d|_{Y×Y}(y1, y2) = d(y1, y2)`; the subspace induced by `Y` is the metric space `(Y, d|_{Y×Y})`. -/
def inducedMetric {X : Type*} [MetricSpace X] (Y : Set X) :
    Subtype Y → Subtype Y → ℝ :=
  fun y1 y2 => dist (y1 : X) (y2 : X)

/-- The metric space structure on a subset induced by the ambient metric. -/
abbrev subspaceMetricSpace {X : Type*} [MetricSpace X] (Y : Set X) :
    MetricSpace (Subtype Y) :=
  inferInstance

/-- Definition 1.6: for `n ≥ 1`, the Euclidean (ℓ^2) metric on `ℝ^n` is `d_{ℓ^2}(x,y) = √(∑ i, (x i - y i)^2)`; the metric space `(ℝ^n, d_{ℓ^2})` is called Euclidean space of dimension `n`. -/
noncomputable abbrev euclideanMetric (n : ℕ) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
  dist

/- Definition 1.1 (Convergence of a real sequence from index `m`). -/
#check (RealSeqConvergesFrom : (ℕ → ℝ) → ℕ → ℝ → Prop)

/- Definition 1.2: the distance function on `ℝ`. -/
#check (Real.dist_eq : ∀ x y : ℝ, dist x y = |x - y|)

/- Lemma 1.1: a real sequence starting at `m` converges to `x` iff
`lim_{n→∞} d(x_n,x)=0`, where `d(a,b)=|a-b|` is the usual metric on `ℝ`. -/
#check (RealSeqConvergesFrom.dist_iff : ∀ (m : Nat) (x : Nat → Real) (x0 : Real),
    RealSeqConvergesFrom x m x0 ↔
      RealSeqConvergesFrom (fun n => dist (x n) x0) m 0)

/- Definition 1.3 (Metric space): a metric satisfies the usual axioms. -/
#check (MetricAxioms : {X : Type*} → (X → X → ℝ) → Prop)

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

/-- Proposition 1.2: the sum of squares of `|x i - y i|` is bounded by the square of the sum. -/
lemma sum_abs_sub_sq_le_sq_sum_abs_sub (n : ℕ) (x y : Fin n → ℝ) :
    (Finset.univ.sum (fun i => |x i - y i| ^ (2 : ℕ))) ≤
      (Finset.univ.sum (fun i => |x i - y i|)) ^ (2 : ℕ) := by
  classical
  have hnonneg :
      ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ |x i - y i| := by
    intro i hi
    exact abs_nonneg (x i - y i)
  simpa using
    (Finset.sum_sq_le_sq_sum_of_nonneg
      (s := (Finset.univ : Finset (Fin n)))
      (f := fun i => |x i - y i|) hnonneg)

/- Proposition 1.2: the ℓ² distance is bounded above by the ℓ¹ distance. -/
#check (l2Distance_le_taxicabMetric : ∀ (n : ℕ) (x y : Fin n → ℝ),
    l2Distance n x y ≤ taxicabMetric n x y)

/- Proposition 1.2: the ℓ¹ distance is bounded by `√n` times the ℓ² distance. -/
#check (taxicabMetric_le_sqrt_n_mul_l2Distance : ∀ (n : ℕ) (x y : Fin n → ℝ),
    taxicabMetric n x y ≤ Real.sqrt (n : ℝ) * l2Distance n x y)

/-- Proposition 1.2: Let `n ≥ 1` and `x,y ∈ ℝ^n`. Define
`d_{ℓ^1}(x,y) = ∑ i, |x i - y i|` and
`d_{ℓ^2}(x,y) = (∑ i, |x i - y i|^2)^{1/2}`. Then
`d_{ℓ^2}(x,y) ≤ d_{ℓ^1}(x,y) ≤ √n * d_{ℓ^2}(x,y)`. -/
theorem l2Distance_le_l1Distance_le_sqrt_n_l2Distance
    (n : ℕ) (hn : 1 ≤ n) (x y : Fin n → ℝ) :
    l2Distance n x y ≤ taxicabMetric n x y ∧
      taxicabMetric n x y ≤ Real.sqrt (n : ℝ) * l2Distance n x y := by
  constructor
  · exact l2Distance_le_taxicabMetric n x y
  · exact taxicabMetric_le_sqrt_n_mul_l2Distance n x y

/-- Proposition 1.3: the range of coordinate differences is nonempty when `n ≥ 1`. -/
lemma prop_1_3_range_abs_sub_nonempty (n : ℕ) (hn : 1 ≤ n) (x y : Fin n → ℝ) :
    (Set.range (fun i : Fin n => |x i - y i|)).Nonempty := by
  have h0 : (0 : ℕ) < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  refine ⟨|x ⟨0, h0⟩ - y ⟨0, h0⟩|, ?_⟩
  exact ⟨⟨0, h0⟩, rfl⟩

/-- Proposition 1.3: the range of coordinate differences is bounded above. -/
lemma prop_1_3_bddAbove_range_abs_sub (n : ℕ) (x y : Fin n → ℝ) :
    BddAbove (Set.range (fun i : Fin n => |x i - y i|)) := by
  exact (Set.finite_range _).bddAbove

/-- Proposition 1.3: each coordinate difference is bounded by the sup norm metric. -/
lemma prop_1_3_abs_sub_le_supNormMetric (n : ℕ) (x y : Fin n → ℝ) :
    ∀ i : Fin n, |x i - y i| ≤ supNormMetric n x y := by
  exact abs_sub_le_supNormMetric n x y

/-- Proposition 1.3: the sup norm metric is nonnegative. -/
lemma prop_1_3_supNormMetric_nonneg (n : ℕ) (hn : 1 ≤ n) (x y : Fin n → ℝ) :
    0 ≤ supNormMetric n x y := by
  exact supNormMetric_nonneg n hn x y

/-- Proposition 1.3: each coordinate difference is bounded by the ℓ² distance. -/
lemma prop_1_3_abs_sub_le_l2Distance (n : ℕ) (x y : Fin n → ℝ) :
    ∀ i : Fin n, |x i - y i| ≤ l2Distance n x y := by
  exact abs_sub_le_l2Distance n x y

/-- Proposition 1.3: the ℓ² distance is bounded by `√n` times the sup norm metric. -/
lemma prop_1_3_l2Distance_le_sqrt_n_mul_supNormMetric
    (n : ℕ) (hn : 1 ≤ n) (x y : Fin n → ℝ) :
    l2Distance n x y ≤ Real.sqrt (n : ℝ) * supNormMetric n x y := by
  exact l2Distance_le_sqrt_n_mul_supNormMetric n hn x y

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

/-- Proposition 1.3: Let `n ≥ 1`. For all `x,y ∈ ℝ^n`, the metrics
`d_{ℓ^∞}` and `d_{ℓ^2}` satisfy `(1/√n) d_{ℓ^2}(x,y) ≤ d_{ℓ^∞}(x,y) ≤ d_{ℓ^2}(x,y)`.
Equivalently, for all `v ∈ ℝ^n`, `(1/√n) ‖v‖_2 ≤ ‖v‖_∞ ≤ ‖v‖_2`. -/
theorem one_div_sqrt_n_l2Distance_le_supNormMetric_le_l2Distance
    (n : ℕ) (hn : 1 ≤ n) (x y : Fin n → ℝ) :
    (1 / Real.sqrt (n : ℝ)) * l2Distance n x y ≤ supNormMetric n x y ∧
      supNormMetric n x y ≤ l2Distance n x y := by
  classical
  constructor
  · have hmain :
        l2Distance n x y ≤ Real.sqrt (n : ℝ) * supNormMetric n x y :=
      l2Distance_le_sqrt_n_mul_supNormMetric n hn x y
    have hnpos : 0 < (n : ℝ) :=
      (Nat.cast_pos).2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := (Real.sqrt_pos).2 hnpos
    have hdiv :
        l2Distance n x y / Real.sqrt (n : ℝ) ≤ supNormMetric n x y := by
      apply (div_le_iff₀' hsqrt_pos).2
      exact hmain
    simpa [div_eq_mul_inv, one_div, mul_comm, mul_left_comm, mul_assoc] using hdiv
  · unfold supNormMetric
    have hnonempty :
        (Set.range (fun i : Fin n => |x i - y i|)).Nonempty :=
      Set.range_nonempty_iff_nonempty.mpr ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hn⟩⟩
    apply csSup_le hnonempty
    intro b hb
    rcases hb with ⟨i, rfl⟩
    exact abs_sub_le_l2Distance n x y i

/-- Proposition 1.4: if a sequence in a metric space converges to `x0` from index `m`,
then any tail starting at `m' ≥ m` also converges to `x0`. -/
theorem tail_converges_of_converges {X : Type*} [MetricSpace X]
    (x : ℤ → X) (m : ℤ) (x0 : X) :
    MetricSeqConvergesFrom x m x0 → ∀ m' ≥ m, MetricSeqConvergesFrom x m' x0 := by
  exact MetricSeqConvergesFrom.tail x m x0

/- Definition 1.9 (Convergence of sequences in metric spaces): integer-indexed convergence from a specified starting index. -/
#check (MetricSeqConvergesFrom : {X : Type*} → [MetricSpace X] → (ℤ → X) → ℤ → X → Prop)

/- Proposition 1.4: if a sequence in a metric space converges to `x0` from index `m`,
then any tail starting at `m' ≥ m` also converges to `x0`. -/
#check (MetricSeqConvergesFrom.tail : ∀ {X : Type*} [MetricSpace X]
    (x : ℤ → X) (m : ℤ) (x0 : X),
    MetricSeqConvergesFrom x m x0 → ∀ m' ≥ m, MetricSeqConvergesFrom x m' x0)

/- Convergence from index `m` with respect to a specified distance function. -/
#check (SeqConvergesFromWith : {X : Type*} → (X → X → ℝ) → (ℕ → X) → ℕ → X → Prop)

/- Proposition 1.5: transfer convergence when one distance is pointwise bounded by another. -/
#check (seqConvergesFromWith_of_le : ∀ {X : Type*} {d1 d2 : X → X → ℝ}
    {x : ℕ → X} {m : ℕ} {x0 : X} (h : ∀ u v, d1 u v ≤ d2 u v),
    SeqConvergesFromWith d2 x m x0 → SeqConvergesFromWith d1 x m x0)

/- Proposition 1.5: transfer convergence under a pointwise bound by a positive multiple. -/
#check (seqConvergesFromWith_of_le_mul : ∀ {X : Type*} {d1 d2 : X → X → ℝ}
    {x : ℕ → X} {m : ℕ} {x0 : X} {C : ℝ} (hC : 0 < C)
    (h : ∀ u v, d1 u v ≤ C * d2 u v),
    SeqConvergesFromWith d2 x m x0 → SeqConvergesFromWith d1 x m x0)

/-- Proposition 1.5: a uniform index for finitely many coordinate bounds. -/
lemma exists_uniform_index_forall_fin (n : ℕ) (m : ℕ) {P : Fin n → ℕ → Prop}
    (h : ∀ j : Fin n, ∃ Nj ≥ m, ∀ k ≥ Nj, P j k) :
    ∃ N ≥ m, ∀ k ≥ N, ∀ j : Fin n, P j k := by
  classical
  cases n with
  | zero =>
      refine ⟨m, le_rfl, ?_⟩
      intro k hk j
      exact (Fin.elim0 j)
  | succ n' =>
      let Nfun : Fin (Nat.succ n') → ℕ := fun j => Classical.choose (h j)
      have hNfun_m : ∀ j, m ≤ Nfun j := by
        intro j
        exact (Classical.choose_spec (h j)).1
      have hNfun_prop : ∀ j, ∀ k ≥ Nfun j, P j k := by
        intro j
        exact (Classical.choose_spec (h j)).2
      let N : ℕ := (Finset.univ : Finset (Fin (Nat.succ n'))).sup Nfun
      have hN_le : ∀ j, Nfun j ≤ N := by
        intro j
        have hj : j ∈ (Finset.univ : Finset (Fin (Nat.succ n'))) := Finset.mem_univ j
        exact
          Finset.le_sup (s := (Finset.univ : Finset (Fin (Nat.succ n')))) (f := Nfun) hj
      have hNm : m ≤ N := by
        have j0 : Fin (Nat.succ n') := ⟨0, Nat.succ_pos n'⟩
        exact le_trans (hNfun_m j0) (hN_le j0)
      refine ⟨N, hNm, ?_⟩
      intro k hk j
      have hk' : Nfun j ≤ k := le_trans (hN_le j) hk
      exact hNfun_prop j k hk'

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

/-- Proposition 1.6: convergence in the discrete metric implies eventual equality. -/
lemma discreteMetric_eventually_eq_of_converges {X : Type*} (x : ℕ → X) (m : ℕ) (x0 : X) :
    SeqConvergesFromWith (discreteMetric (X := X)) x m x0 →
      ∃ N ≥ m, ∀ n ≥ N, x n = x0 := by
  exact (discreteMetric_converges_iff_eventually_eq x m x0).mp

/-- Proposition 1.6: eventual equality implies convergence in the discrete metric. -/
lemma discreteMetric_converges_of_eventually_eq {X : Type*} (x : ℕ → X) (m : ℕ) (x0 : X) :
    (∃ N ≥ m, ∀ n ≥ N, x n = x0) →
      SeqConvergesFromWith (discreteMetric (X := X)) x m x0 := by
  exact (discreteMetric_converges_iff_eventually_eq x m x0).mpr

/- Proposition 1.6 (Convergence in the discrete metric): a sequence converges to `x0` with
respect to the discrete metric iff it is eventually constantly equal to `x0`. -/
#check (discreteMetric_converges_iff_eventually_eq : ∀ {X : Type*}
    (x : ℕ → X) (m : ℕ) (x0 : X),
    SeqConvergesFromWith (discreteMetric (X := X)) x m x0 ↔
      ∃ N ≥ m, ∀ n ≥ N, x n = x0)

/-- Proposition 1.7 (Uniqueness of limits): if a sequence converges to `x0` and also to `x1`
with respect to a metric `d`, then `x0 = x1`. -/
theorem metric_limit_unique {X : Type*} [MetricSpace X]
    (x : ℕ → X) (m : ℕ) (x0 x1 : X) :
    SeqConvergesFromWith (d := dist) x m x0 →
      SeqConvergesFromWith (d := dist) x m x1 →
      x0 = x1 := by
  intro hx0 hx1
  exact tendsto_nhds_unique
    ((SeqConvergesFromWith.dist_iff_tendsto x m x0).mp hx0)
    ((SeqConvergesFromWith.dist_iff_tendsto x m x1).mp hx1)

/-- Proposition 1.8: Let `(X, d)` be a metric space and let `f : X → X` be a
bijection. Define `d'(x,y) = d (f x) (f y)`. Then `d'` is a metric on `X`. -/
theorem metricAxioms_comp_bijective {X : Type*} {d : X → X → ℝ}
    (hd : TaoMetricAxioms d) {f : X → X} (hf : Function.Bijective f) :
    TaoMetricAxioms (fun x y => d (f x) (f y)) := by
  exact hd.comap f hf.1

/-- Proposition 1.9 (prop:1.9): `0` and `1` lie in the closed unit interval. -/
lemma zero_mem_Icc_zero_one_and_one_mem_Icc_zero_one :
    (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  exact ⟨unitInterval.zero_mem, unitInterval.one_mem⟩

/-- Proposition 1.9 (prop:1.9): the map on the closed unit interval that sends
`0` to `1`, `1` to `0`, and fixes every `x ∈ (0,1)`. -/
noncomputable def swapEndpointsOnUnitInterval :
    {x : ℝ // x ∈ Set.Icc (0 : ℝ) 1} → {x : ℝ // x ∈ Set.Icc (0 : ℝ) 1} :=
  fun x =>
    if _ : (x : ℝ) = 0 then
      ⟨1, (zero_mem_Icc_zero_one_and_one_mem_Icc_zero_one).2⟩
    else if _ : (x : ℝ) = 1 then
      ⟨0, (zero_mem_Icc_zero_one_and_one_mem_Icc_zero_one).1⟩
    else
      x

/-- Proposition 1.9 (prop:1.9): the metric `d'(x,y)=|f(x)-f(y)|` on the closed
unit interval induced by `swapEndpointsOnUnitInterval`. -/
noncomputable def swapEndpointsMetric
    (x y : {x : ℝ // x ∈ Set.Icc (0 : ℝ) 1}) : ℝ :=
  |(swapEndpointsOnUnitInterval x : ℝ) - (swapEndpointsOnUnitInterval y : ℝ)|

/- Proposition 1.9 (prop:1.9): `1/n` lies in `[0,1]` for positive `n`. -/
#check (one_div_mem_Icc_zero_one_of_nat_pos : ∀ (n : ℕ) (hn : n ≠ 0),
    ((1 : ℝ) / (n : ℝ)) ∈ Set.Icc (0 : ℝ) 1)

end Section01
end Chap01

end
