import ReasLib.Analysis.Convex.Conjugate.NegativeEntropy
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_16

open scoped BigOperators

noncomputable section

#check (negative_entropy_on_stdSimplex_toReal_of_mem : ∀ {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ (stdSimplex ℝ (Fin n))),
    (negative_entropy_on_stdSimplex n x).toReal = ∑ i, x i * Real.log (x i))

#check (convexOn_mul_log_sub_half_sq : 
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1)
      (fun x : ℝ ↦ x * Real.log x - x ^ (2 : ℕ) / 2))

#check (weighted_square_defect_eq : ∀ {a b u v : ℝ} (hab : a + b = 1),
    a * u ^ (2 : ℕ) + b * v ^ (2 : ℕ) - (a * u + b * v) ^ (2 : ℕ) =
      a * b * (u - v) ^ (2 : ℕ))

#check (coordEntropyGap_ge_weightedSquareDefect : ∀ {u v a b : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
    ((a * u + b * v) * Real.log (a * u + b * v)) + (a * b / 2) * (u - v) ^ (2 : ℕ) ≤
      a * (u * Real.log u) + b * (v * Real.log v))

#check (entropyJensenGap_ge_l2Square : ∀ {n : ℕ} {x y : Fin n → ℝ} (hx : x ∈ (stdSimplex ℝ (Fin n))) (hy : y ∈ (stdSimplex ℝ (Fin n))) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
    (negative_entropy_on_stdSimplex n (a • x + b • y)).toReal +
        (a * b / 2) * ∑ i, (x i - y i) ^ (2 : ℕ) ≤
      a * (negative_entropy_on_stdSimplex n x).toReal +
        b * (negative_entropy_on_stdSimplex n y).toReal)

#check (simplexCoords_eq_zero_of_add_eq_zero : ∀ {n : ℕ} {x y : Fin n → ℝ} (hx : x ∈ (stdSimplex ℝ (Fin n))) (hy : y ∈ (stdSimplex ℝ (Fin n))) {i : Fin n}
    (hxy : x i + y i = 0),
    x i = 0 ∧ y i = 0)

#check (segmentSupportSum_eq_one : ∀ {n : ℕ} {x y : Fin n → ℝ} (hx : x ∈ (stdSimplex ℝ (Fin n))) (hy : y ∈ (stdSimplex ℝ (Fin n))) (t : ℝ),
    Finset.sum (Finset.univ.filter (fun i ↦ x i + y i ≠ 0))
      (fun i ↦ (1 - t) * x i + t * y i) = 1)

#check (segmentCoordinate_pos_of_mem_support : ∀ {n : ℕ} {x y : Fin n → ℝ} (hx : x ∈ (stdSimplex ℝ (Fin n))) (hy : y ∈ (stdSimplex ℝ (Fin n))) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) {i : Fin n}
    (hi : i ∈ Finset.univ.filter (fun j ↦ x j + y j ≠ 0)),
    0 < (1 - t) * x i + t * y i)

#check (weightedL1Square_le_segmentReciprocalForm : ∀ {n : ℕ} {x y : Fin n → ℝ} (hx : x ∈ (stdSimplex ℝ (Fin n))) (hy : y ∈ (stdSimplex ℝ (Fin n))) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1),
    (∑ i : Fin n, |y i - x i|) ^ (2 : ℕ) ≤
      Finset.sum (Finset.univ.filter (fun i ↦ x i + y i ≠ 0))
        (fun i ↦ |y i - x i| ^ (2 : ℕ) / ((1 - t) * x i + t * y i)))

#check (entropyJensenGap_ge_l1Square : ∀ {n : ℕ} {x y : Fin n → ℝ} (hx : x ∈ (stdSimplex ℝ (Fin n))) (hy : y ∈ (stdSimplex ℝ (Fin n))) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
    (negative_entropy_on_stdSimplex n (a • x + b • y)).toReal +
        (a * b / 2) * (∑ i : Fin n, |x i - y i|) ^ (2 : ℕ) ≤
      a * (negative_entropy_on_stdSimplex n x).toReal +
        b * (negative_entropy_on_stdSimplex n y).toReal)

/- Proposition 5.14 (1): negative entropy on the standard simplex is strongly convex
with modulus one for the L1 norm. -/
#check (negative_entropy_on_stdSimplex_is_one_strongly_convex_l1 : ∀ {n : ℕ},
    StrongConvexOn
      (Set.preimage (WithLp.ofLp : WithLp 1 (Fin n → ℝ) → Fin n → ℝ) (stdSimplex ℝ (Fin n)))
      1
      (fun x : WithLp 1 (Fin n → ℝ) ↦
        (negative_entropy_on_stdSimplex n ((WithLp.ofLp : WithLp 1 (Fin n → ℝ) → Fin n → ℝ) x)).toReal))

/- Proposition 5.14 (2): negative entropy on the standard simplex is strongly convex
with modulus one for the Euclidean norm. -/
#check (negative_entropy_on_stdSimplex_is_one_strongly_convex_l2 : ∀ {n : ℕ},
    StrongConvexOn
      (Set.preimage (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) (stdSimplex ℝ (Fin n)))
      1
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        (negative_entropy_on_stdSimplex n ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) x)).toReal))
