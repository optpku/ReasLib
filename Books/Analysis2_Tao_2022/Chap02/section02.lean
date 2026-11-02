module

public import ReasLib.Topology.Polynomial
public import ReasLib.Analysis.MetricSpace.ProdSum
public import ReasLib.Analysis.Order.LiminfLimsup
public import ReasLib.Topology.SeparateContinuity
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.Algebra.Order.Group
public import Mathlib.Logic.Function.Defs

@[expose] public section

section Chap02
section Section02

open Filter

/- Original source contract, expressed by the canonical API below:
def pairing {X Y Z : Type*} (f : X → Y) (g : X → Z) : X → Y × Z
-/
/- Definition 2.2: Pairing of functions. For functions `f : X → Y` and
`g : X → Z`, the pairing `(f,g)` is the function `X → Y × Z` given by
`x ↦ (f x, g x)`. -/
#check (Function.prod : ∀ {X Y Z : Type*}, (X → Y) → (X → Z) → X → Y × Z)
#check (Function.prod_apply : ∀ {X Y Z : Type*} (f : X → Y) (g : X → Z) (x : X),
    Function.prod f g x = (f x, g x))

/-- Lemma 2.1: For functions `f, g : X → ℝ` and their direct sum
`(f, g) : X → ℝ × ℝ` with the Euclidean metric: (a) for any `x0`, `f` and `g`
are both continuous at `x0` iff `(f, g)` is continuous at `x0`; (b) `f` and
`g` are both continuous iff `(f, g)` is continuous. -/
public lemma continuousAt_and_continuous_pairing_iff {X : Type*} [TopologicalSpace X]
    (f g : X → ℝ) :
    (∀ x0 : X, (ContinuousAt f x0 ∧ ContinuousAt g x0) ↔
        ContinuousAt (Function.prod f g) x0) ∧
      ((Continuous f ∧ Continuous g) ↔ Continuous (Function.prod f g)) := by
  constructor
  · intro x0
    constructor
    · intro h
      rcases h with ⟨hf, hg⟩
      change ContinuousAt (fun x : X => (f x, g x)) x0
      exact ContinuousAt.prodMk hf hg
    · intro hpair
      have hf : ContinuousAt (fun x : X => (Function.prod f g x).1) x0 :=
        ContinuousAt.fst hpair
      have hg : ContinuousAt (fun x : X => (Function.prod f g x).2) x0 :=
        ContinuousAt.snd hpair
      have hf' : ContinuousAt f x0 := by
        simpa [Function.prod] using hf
      have hg' : ContinuousAt g x0 := by
        simpa [Function.prod] using hg
      exact And.intro hf' hg'
  · constructor
    · intro h
      rcases h with ⟨hf, hg⟩
      change Continuous (fun x : X => (f x, g x))
      exact Continuous.prodMk hf hg
    · intro hpair
      have hf : Continuous (fun x : X => (Function.prod f g x).1) :=
        Continuous.fst hpair
      have hg : Continuous (fun x : X => (Function.prod f g x).2) :=
        Continuous.snd hpair
      have hf' : Continuous f := by
        simpa [Function.prod] using hf
      have hg' : Continuous g := by
        simpa [Function.prod] using hg
      exact And.intro hf' hg'

/-- Lemma 2.2: The functions `+`, `-`, `·`, `max`, and `min` on `ℝ × ℝ` are
continuous; the division function `(x,y) ↦ x / y` is continuous on
`ℝ × (ℝ \ {0})`; and for each `c : ℝ`, the function `m_c(x) = c * x` is
continuous. -/
public lemma continuous_real_operations_and_scalar_mul :
    Continuous (fun p : ℝ × ℝ => p.1 + p.2) ∧
      Continuous (fun p : ℝ × ℝ => p.1 - p.2) ∧
        Continuous (fun p : ℝ × ℝ => p.1 * p.2) ∧
          Continuous (fun p : ℝ × ℝ => max p.1 p.2) ∧
            Continuous (fun p : ℝ × ℝ => min p.1 p.2) ∧
              Continuous (fun p : ℝ × {y : ℝ // y ≠ 0} => p.1 / p.2) ∧
                (∀ c : ℝ, Continuous (fun x : ℝ => c * x)) := by
  constructor
  · simpa using! (continuous_fst.add continuous_snd)
  constructor
  · simpa using! (continuous_fst.sub continuous_snd)
  constructor
  · simpa using! (continuous_fst.mul continuous_snd)
  constructor
  · simpa using (continuous_max : Continuous (fun p : ℝ × ℝ => max p.1 p.2))
  constructor
  · simpa using (continuous_min : Continuous (fun p : ℝ × ℝ => min p.1 p.2))
  constructor
  ·
    have hfst :
        Continuous (fun p : ℝ × {y : ℝ // y ≠ 0} => p.1) := continuous_fst
    have hsnd :
        Continuous (fun p : ℝ × {y : ℝ // y ≠ 0} => (p.2 : ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    have hdiv :
        Continuous (fun p : ℝ × {y : ℝ // y ≠ 0} => p.1 / (p.2 : ℝ)) :=
      Continuous.div hfst hsnd (fun p => p.2.property)
    simpa using hdiv
  ·
    intro c
    simpa using! (continuous_const.mul continuous_id)

/- Original source contract, expressed by the canonical API below:
lemma helperForTheorem_2_4_continuousAt_const_mul {X : Type*} [TopologicalSpace X]
    (c : ℝ) {f : X → ℝ} {x0 : X} (hf : ContinuousAt f x0) :
    ContinuousAt (fun x => c * f x) x0
-/
/- The canonical theorem takes the continuity proof before the scalar. -/
/- Helper for Theorem 2.4: continuity of constant multiplication at a point. -/
#check (ContinuousAt.const_mul : ∀ {X : Type*} [TopologicalSpace X] {f : X → ℝ} {x0 : X},
    ContinuousAt f x0 → ∀ c : ℝ, ContinuousAt (fun x => c * f x) x0)

/- Original source contract, expressed by the canonical API below:
lemma helperForTheorem_2_4_continuous_const_mul {X : Type*} [TopologicalSpace X]
    (c : ℝ) {f : X → ℝ} (hf : Continuous f) :
    Continuous (fun x => c * f x)
-/
/- The canonical theorem takes the continuity proof before the scalar. -/
/- Helper for Theorem 2.4: continuity of constant multiplication. -/
#check (Continuous.const_mul : ∀ {X : Type*} [TopologicalSpace X] {f : X → ℝ},
    Continuous f → ∀ c : ℝ, Continuous (fun x => c * f x))

/- Original source contract, expressed by the canonical API below:
lemma helperForTheorem_2_4_continuousAt_div_of_forall_ne_zero {X : Type*}
    [TopologicalSpace X] {f g : X → ℝ} {x0 : X} (hf : ContinuousAt f x0)
    (hg : ContinuousAt g x0) (hgnz : ∀ x, g x ≠ 0) :
    ContinuousAt (fun x => f x / g x) x0
-/
/- Canonical division needs only nonvanishing at the base point; the original global
hypothesis supplies this by evaluation at that point. -/
/- Helper for Theorem 2.4: continuity of division under a global nonvanishing. -/
#check (ContinuousAt.div : ∀ {X : Type*} [TopologicalSpace X] {f g : X → ℝ} {x0 : X},
    ContinuousAt f x0 → ContinuousAt g x0 → g x0 ≠ 0 →
      ContinuousAt (fun x => f x / g x) x0)

/-- Theorem 2.4: (a) If `f` and `g` are continuous at `x0`, then `f + g`,
`f - g`, `f g`, `max f g`, `min f g`, and `c f` are continuous at `x0`, and if
`g(x) ≠ 0` for all `x`, then `f/g` is continuous at `x0`. (b) If `f` and `g`
are continuous, then the same operations are continuous, and if `g(x) ≠ 0` for
all `x`, then `f/g` is continuous. -/
public theorem continuous_operations_at_and_continuous {X : Type*} [MetricSpace X]
    (f g : X → ℝ) (c : ℝ) (x0 : X) :
    ((ContinuousAt f x0 ∧ ContinuousAt g x0) →
        (ContinuousAt (fun x => f x + g x) x0 ∧
          ContinuousAt (fun x => f x - g x) x0 ∧
            ContinuousAt (fun x => f x * g x) x0 ∧
              ContinuousAt (fun x => max (f x) (g x)) x0 ∧
                ContinuousAt (fun x => min (f x) (g x)) x0 ∧
                  ContinuousAt (fun x => c * f x) x0 ∧
                    ((∀ x : X, g x ≠ 0) →
                      ContinuousAt (fun x => f x / g x) x0))) ∧
      ((Continuous f ∧ Continuous g) →
        (Continuous (fun x => f x + g x) ∧
          Continuous (fun x => f x - g x) ∧
            Continuous (fun x => f x * g x) ∧
              Continuous (fun x => max (f x) (g x)) ∧
              Continuous (fun x => min (f x) (g x)) ∧
                Continuous (fun x => c * f x) ∧
                    ((∀ x : X, g x ≠ 0) →
                      Continuous (fun x => f x / g x)))) := by
  constructor
  · intro h
    rcases h with ⟨hf, hg⟩
    constructor
    · exact hf.add hg
    constructor
    · exact hf.sub hg
    constructor
    · exact hf.mul hg
    constructor
    · exact hf.max hg
    constructor
    · exact hf.min hg
    constructor
    · exact hf.const_mul c
    · intro hgnz
      exact hf.div hg (hgnz x0)
  · intro h
    rcases h with ⟨hf, hg⟩
    constructor
    · exact hf.add hg
    constructor
    · exact hf.sub hg
    constructor
    · exact hf.mul hg
    constructor
    · exact hf.max hg
    constructor
    · exact hf.min hg
    constructor
    · exact hf.const_mul c
    · intro hgnz
      exact hf.div hg hgnz

/- Original source contract, expressed by the canonical API below:
theorem continuous_abs_comp {X : Type*} [MetricSpace X] (f : X → ℝ)
    (hf : Continuous f) : Continuous (fun x => |f x|)
-/
/- The function parameter is implicit in the canonical theorem. -/
/- Proposition 2.6: If `f : X → ℝ` is continuous on a metric space, then the
function `|f|` defined by `|f| (x) = |f x|` is continuous on `X`. -/
#check (Continuous.abs : ∀ {X : Type*} [MetricSpace X] {f : X → ℝ},
    Continuous f → Continuous (fun x => |f x|))

/-- Proposition 2.7: The coordinate projections `π₁, π₂ : ℝ × ℝ → ℝ` are
continuous, and if `(X, d)` is a metric space with `f : ℝ → X` continuous,
then `g₁(x,y) = f x` and `g₂(x,y) = f y` are continuous. -/
public theorem continuous_projections_and_coordinate_comp :
    (Continuous (fun p : ℝ × ℝ => p.1) ∧
        Continuous (fun p : ℝ × ℝ => p.2)) ∧
      (∀ {X : Type*} [MetricSpace X] {f : ℝ → X}, Continuous f →
        (Continuous (fun p : ℝ × ℝ => f p.1) ∧
          Continuous (fun p : ℝ × ℝ => f p.2))) := by
  constructor
  · constructor
    · simpa using (continuous_fst : Continuous (fun p : ℝ × ℝ => p.1))
    · simpa using (continuous_snd : Continuous (fun p : ℝ × ℝ => p.2))
  · intro X _ f hf
    constructor
    ·
      simpa using!
        (hf.comp (continuous_fst : Continuous (fun p : ℝ × ℝ => p.1)))
    ·
      simpa using!
        (hf.comp (continuous_snd : Continuous (fun p : ℝ × ℝ => p.2)))

/- Helper for Proposition 2.8: continuity of a single monomial term. -/
/- The original proved step is incorporated in the responsible shared theorem:
lemma helperForProposition_2_8_continuous_monomial
    (c0 : ℝ) (i j : ℕ) :
    Continuous (fun p : ℝ × ℝ => c0 * (p.1 ^ i) * (p.2 ^ j))
-/

/- Helper for Proposition 2.8: continuity of the finite double sum defining `P`. -/
/- The original proved step is incorporated in the responsible shared theorem:
lemma helperForProposition_2_8_continuous_double_sum
    (n m : ℕ) (c : ℕ → ℕ → ℝ) :
    Continuous (fun p : ℝ × ℝ =>
      Finset.sum (Finset.range (n + 1)) fun i =>
        Finset.sum (Finset.range (m + 1)) fun j =>
          c i j * (p.1 ^ i) * (p.2 ^ j))
-/

/- Original source contract, expressed by the canonical API below:
lemma helperForProposition_2_8_continuous_comp
    {X : Type*} [MetricSpace X] {P : ℝ × ℝ → ℝ}
    (hP : Continuous P) {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => P (f x, g x))
-/
/- The canonical theorem interleaves the two implicit function parameters with their
continuity proofs. -/
/- Helper for Proposition 2.8: continuity after composing with a pair of continuous maps. -/
#check (Continuous.comp₂ : ∀ {X : Type*} [MetricSpace X] {P : ℝ × ℝ → ℝ},
    Continuous P → ∀ {f : X → ℝ}, Continuous f →
      ∀ {g : X → ℝ}, Continuous g → Continuous (fun x => P (f x, g x)))

/- Proposition 2.8: For integers `n, m ≥ 0` and coefficients `c_{ij} ∈ ℝ`,
define `P(x,y) = ∑_{i=0}^n ∑_{j=0}^m c_{ij} x^i y^j`. Then `P` is continuous
on `ℝ × ℝ`. Moreover, for any metric space `X` and continuous `f, g : X → ℝ`,
the map `x ↦ P (f x, g x)` is continuous. -/
#check (continuous_polynomial_two_variables : ∀ (n m : ℕ) (c : ℕ → ℕ → ℝ),
    let P : ℝ × ℝ → ℝ :=
        fun p =>
          Finset.sum (Finset.range (n + 1)) fun i =>
            Finset.sum (Finset.range (m + 1)) fun j =>
              c i j * (p.1 ^ i) * (p.2 ^ j)
    ;
    Continuous P ∧
      (∀ {X : Type*} [MetricSpace X] {f g : X → ℝ},
        Continuous f → Continuous g → Continuous (fun x => P (f x, g x))))

/- Original source contract, expressed by the canonical API below:
lemma helperForProposition_2_9_continuous_pairing {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : X → Y) (g : X → Z) (hf : Continuous f) (hg : Continuous g) :
    Continuous (pairing f g)
-/
/- The two function parameters are implicit in the canonical theorem. -/
/- Helper for Proposition 2.9: continuity of the pairing map into a product. -/
#check (Continuous.prodMk : ∀ {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : X → Y} {g : X → Z}, Continuous f → Continuous g → Continuous (Function.prod f g))

/- Original source contract, expressed by the canonical API below:
theorem continuous_pairing_euclidean {X : Type*} [TopologicalSpace X] {m n : ℕ}
    (f : X → EuclideanSpace ℝ (Fin m)) (g : X → EuclideanSpace ℝ (Fin n))
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (pairing f g)
-/
/- The two function parameters are implicit in the canonical theorem. -/
/- Proposition 2.9: If `X` is a topological space and `f : X → ℝ^m`,
`g : X → ℝ^n` are continuous (with the Euclidean topologies), then the map
`x ↦ (f x, g x)` into `ℝ^m × ℝ^n ≃ ℝ^{m+n}` is continuous. -/
#check (Continuous.prodMk : ∀ {X : Type*} [TopologicalSpace X] {m n : ℕ}
    {f : X → EuclideanSpace ℝ (Fin m)} {g : X → EuclideanSpace ℝ (Fin n)},
    Continuous f → Continuous g → Continuous (Function.prod f g))

/- Helper for Proposition 2.10: continuity of a monomial on `ℝ^k`. -/
/- The original proved step is incorporated in the responsible shared theorem:
lemma helperForProposition_2_10_continuous_monomial (k : ℕ) (multi : Fin k → ℕ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin k) =>
      Finset.prod Finset.univ (fun j => x j ^ (multi j)))
-/

/- Helper for Proposition 2.10: continuity of a weighted monomial term. -/
/- The original proved step is incorporated in the responsible shared theorem:
lemma helperForProposition_2_10_continuous_weighted_monomial (k : ℕ)
    (I : Finset (Fin k → ℕ)) (c : {i // i ∈ I} → ℝ) (i : {i // i ∈ I}) :
    Continuous (fun x : EuclideanSpace ℝ (Fin k) =>
      c i * Finset.prod Finset.univ (fun j => x j ^ (i.1 j)))
-/

/- Proposition 2.10: Let `k ≥ 1`, let `I ⊆ ℕ^k` be finite, let `c : I → ℝ`,
and define `P : ℝ^k → ℝ` by
`P(x_1, ..., x_k) = ∑_{(i_1, ..., i_k) ∈ I} c(i_1, ..., i_k) * x_1^{i_1} * ... * x_k^{i_k}`.
Then `P` is continuous on `ℝ^k` (with the Euclidean topology). -/
#check (continuous_polynomial_multi_index : ∀ (k : ℕ) (hk : 1 ≤ k)
    (I : Finset (Fin k → ℕ)) (c : {i // i ∈ I} → ℝ),
    let P : EuclideanSpace ℝ (Fin k) → ℝ :=
        fun x =>
          Finset.sum I.attach (fun i =>
            c i * Finset.prod Finset.univ (fun j => x j ^ (i.1 j)))
    ;
    Continuous P)

/- Sum distance on a product of metric spaces:
`d((x,y),(x',y')) = dist x x' + dist y y'`. -/
#check (prodSumDist : ∀ (X Y : Type*) [MetricSpace X] [MetricSpace Y],
    (X × Y) → (X × Y) → ℝ)
#check (prodSumDist_apply : ∀ (X Y : Type*) [MetricSpace X] [MetricSpace Y]
    (p q : X × Y), prodSumDist X Y p q = dist p.1 q.1 + dist p.2 q.2)

/- Helper for Proposition 2.11: sum distance vanishes on identical points. -/
#check (prodSumDist_self : ∀ (X Y : Type*)
    [MetricSpace X] [MetricSpace Y],
    ∀ p : X × Y, prodSumDist (X:=X) (Y:=Y) p p = 0)

/- Helper for Proposition 2.11: sum distance is symmetric. -/
#check (prodSumDist_comm : ∀ (X Y : Type*)
    [MetricSpace X] [MetricSpace Y],
    ∀ p q : X × Y,
      prodSumDist (X:=X) (Y:=Y) p q = prodSumDist (X:=X) (Y:=Y) q p)

/- Helper for Proposition 2.11: sum distance satisfies the triangle inequality. -/
#check (prodSumDist_triangle : ∀ (X Y : Type*)
    [MetricSpace X] [MetricSpace Y],
    ∀ p q r : X × Y,
      prodSumDist (X:=X) (Y:=Y) p r ≤
        prodSumDist (X:=X) (Y:=Y) p q + prodSumDist (X:=X) (Y:=Y) q r)

/- Helper for Proposition 2.11: zero sum distance implies equality. -/
#check (eq_of_prodSumDist_eq_zero : ∀ (X Y : Type*)
    [MetricSpace X] [MetricSpace Y],
    ∀ {p q : X × Y},
      prodSumDist (X:=X) (Y:=Y) p q = 0 → p = q)

/- Proposition 2.11: For metric spaces `(X, d_X)` and `(Y, d_Y)`, the function
`d_{X×Y}((x,y),(x',y')) = d_X(x,x') + d_Y(y,y')` is a metric on `X × Y`, hence
`(X × Y, d_{X×Y})` is a metric space. -/
#check (metricSpace_prod_sum_dist : ∀ (X Y : Type*) [MetricSpace X] [MetricSpace Y],
    ∃ m : MetricSpace (X × Y), m.dist = prodSumDist (X:=X) (Y:=Y))

/- Helper for Proposition 2.12: extract a two-variable ε-band from continuity. -/
/- The original proved step is incorporated in the responsible shared theorem:
lemma helperForProposition_2_12_eventually_Ioo_of_continuousAt
    (f : ℝ × ℝ → ℝ) (x0 y0 : ℝ) (hf : ContinuousAt f (x0, y0)) :
    ∀ {ε : ℝ}, 0 < ε →
      ∀ᶠ x in nhds x0, ∀ᶠ y in nhds y0,
        f (x, y) ∈ Set.Ioo (f (x0, y0) - ε) (f (x0, y0) + ε)
-/

/- The shared theorem makes the function and both base points implicit; its specialization
retains the original joint-continuity hypothesis and conclusion. -/
/- Helper for Proposition 2.12: outer limsup (inner `y`) tends to `f (x0,y0)`. -/
#check (ContinuousAt.tendsto_limsup_nhds_right : ∀ {f : ℝ × ℝ → ℝ} {x0 y0 : ℝ},
    ContinuousAt f (x0, y0) →
    Filter.Tendsto (fun x => Filter.limsup (fun y => f (x, y)) (nhds y0)) (nhds x0)
      (nhds (f (x0, y0))))

/- The shared theorem makes the function and both base points implicit; its specialization
retains the original joint-continuity hypothesis and conclusion. -/
/- Helper for Proposition 2.12: outer liminf (inner `y`) tends to `f (x0,y0)`. -/
#check (ContinuousAt.tendsto_liminf_nhds_right : ∀ {f : ℝ × ℝ → ℝ} {x0 y0 : ℝ},
    ContinuousAt f (x0, y0) →
    Filter.Tendsto (fun x => Filter.liminf (fun y => f (x, y)) (nhds y0)) (nhds x0)
      (nhds (f (x0, y0))))

/- Original source contract, expressed by the canonical API below:
lemma helperForProposition_2_12_tendsto_nhds_forces_value_at_point
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y]
    {x0 : X} {g : X → Y} {a : Y} (h : Filter.Tendsto g (nhds x0) (nhds a)) :
    g x0 = a
-/
/- Helper for Proposition 2.12: a `nhds`-limit forces the point value in a `T1` space. -/
#check (eq_of_tendsto_nhds : ∀ {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y]
    {x0 : X} {g : X → Y} {a : Y} (h : Filter.Tendsto g (nhds x0) (nhds a)),
    g x0 = a)

/- Helper for Proposition 2.12: identify section limits at the point. -/
/- The original proved step is incorporated in the responsible shared theorem:
lemma helperForProposition_2_12_limUnder_section_at_point_eq
    (f : ℝ × ℝ → ℝ) (x0 y0 : ℝ) (hf : ContinuousAt f (x0, y0)) :
    limUnder (nhds y0) (fun y => f (x0, y)) = f (x0, y0) ∧
      limUnder (nhds x0) (fun x => f (x, y0)) = f (x0, y0)
-/

/- Proposition 2.12: If `f : ℝ × ℝ → ℝ` is continuous at `(x0, y0)`, then
`lim_{x→x0} limsup_{y→y0} f(x, y) = lim_{y→y0} limsup_{x→x0} f(x, y) = f(x0, y0)`
and
`lim_{x→x0} liminf_{y→y0} f(x, y) = lim_{y→y0} liminf_{x→x0} f(x, y) = f(x0, y0)`.
In particular, if both iterated limits exist, then
`lim_{x→x0} lim_{y→y0} f(x, y) = lim_{y→y0} lim_{x→x0} f(x, y)`. -/
#check (iterated_limsup_liminf_eq_of_continuousAt : ∀ (f : ℝ × ℝ → ℝ) (x0 y0 : ℝ) (hf : ContinuousAt f (x0, y0)),
    (Filter.Tendsto (fun x => Filter.limsup (fun y => f (x, y)) (nhds y0)) (nhds x0)
        (nhds (f (x0, y0))) ∧
      Filter.Tendsto (fun y => Filter.limsup (fun x => f (x, y)) (nhds x0)) (nhds y0)
        (nhds (f (x0, y0)))) ∧
    (Filter.Tendsto (fun x => Filter.liminf (fun y => f (x, y)) (nhds y0)) (nhds x0)
        (nhds (f (x0, y0))) ∧
      Filter.Tendsto (fun y => Filter.liminf (fun x => f (x, y)) (nhds x0)) (nhds y0)
        (nhds (f (x0, y0)))) ∧
    (∀ {L1 L2 : ℝ},
        Filter.Tendsto (fun x => limUnder (nhds y0) (fun y => f (x, y))) (nhds x0) (nhds L1) →
        Filter.Tendsto (fun y => limUnder (nhds x0) (fun x => f (x, y))) (nhds y0) (nhds L2) →
        L1 = L2))

/-- Proposition 2.13: A jointly continuous function `f : ℝ × ℝ → ℝ` is
continuous in each variable separately; for each `x`, the map `y ↦ f (x, y)`
is continuous, and for each `y`, the map `x ↦ f (x, y)` is continuous. -/
public theorem continuous_in_each_variable_of_continuous (f : ℝ × ℝ → ℝ)
    (hf : Continuous f) :
    (∀ x : ℝ, Continuous (fun y : ℝ => f (x, y))) ∧
      (∀ y : ℝ, Continuous (fun x : ℝ => f (x, y))) := by
  constructor
  · intro x
    simpa using! hf.comp (Continuous.prodMk_right x)
  · intro y
    simpa using! hf.comp (Continuous.prodMk_left y)

/- The function `f(x,y) = xy / (x^2 + y^2)` for `(x,y) ≠ (0,0)`, and `0` at `(0,0)`. -/
#check (separateContinuityExample : ℝ × ℝ → ℝ)
#check (separateContinuityExample_apply : ∀ p : ℝ × ℝ,
    separateContinuityExample p =
      if p = (0, 0) then 0 else (p.1 * p.2) / (p.1 ^ 2 + p.2 ^ 2))

/- Helper for Proposition 2.14: nonvanishing of `x^2 + y^2` when `x ≠ 0`. -/
/- The original proved step is incorporated in the responsible shared theorem:
lemma helperForProposition_2_14_denominator_ne_zero_of_left_ne_zero {x : ℝ} (hx : x ≠ 0) :
    ∀ y : ℝ, x ^ 2 + y ^ 2 ≠ 0
-/

/- Helper for Proposition 2.14: nonvanishing of `x^2 + y^2` when `y ≠ 0`. -/
/- The original proved step is incorporated in the responsible shared theorem:
lemma helperForProposition_2_14_denominator_ne_zero_of_right_ne_zero {y : ℝ} (hy : y ≠ 0) :
    ∀ x : ℝ, x ^ 2 + y ^ 2 ≠ 0
-/

/- Helper for Proposition 2.14: continuity of the rational expression with fixed nonzero `x`. -/
/- The original proved step is incorporated in the responsible shared theorem:
lemma helperForProposition_2_14_continuous_rational_fix_left {x : ℝ} (hx : x ≠ 0) :
    Continuous (fun y : ℝ => (x * y) / (x ^ 2 + y ^ 2))
-/

/- Helper for Proposition 2.14: continuity of the rational expression with fixed nonzero `y`. -/
/- The original proved step is incorporated in the responsible shared theorem:
lemma helperForProposition_2_14_continuous_rational_fix_right {y : ℝ} (hy : y ≠ 0) :
    Continuous (fun x : ℝ => (x * y) / (x ^ 2 + y ^ 2))
-/

/- Helper for Proposition 2.14: simplify the `y`-section when `x ≠ 0`. -/
/- The original proved step is incorporated in the responsible shared theorem:
lemma helperForProposition_2_14_simp_section_of_left_ne_zero {x : ℝ} (hx : x ≠ 0) :
    (fun y : ℝ => separateContinuityExample (x, y)) =
      (fun y : ℝ => (x * y) / (x ^ 2 + y ^ 2))
-/

/- Helper for Proposition 2.14: simplify the `x`-section when `y ≠ 0`. -/
/- The original proved step is incorporated in the responsible shared theorem:
lemma helperForProposition_2_14_simp_section_of_right_ne_zero {y : ℝ} (hy : y ≠ 0) :
    (fun x : ℝ => separateContinuityExample (x, y)) =
      (fun x : ℝ => (x * y) / (x ^ 2 + y ^ 2))
-/

/- Helper for Proposition 2.14: the `y`-section at `x = 0` is identically zero. -/
#check (separateContinuityExample_section_left_zero : (fun y : ℝ => separateContinuityExample (0, y)) = (fun _ => (0 : ℝ)))

/- Helper for Proposition 2.14: the `x`-section at `y = 0` is identically zero. -/
#check (separateContinuityExample_section_right_zero : (fun x : ℝ => separateContinuityExample (x, 0)) = (fun _ => (0 : ℝ)))

/- Proposition 2.14: For the function `f : ℝ × ℝ → ℝ` defined by
`f(x,y) = xy / (x^2 + y^2)` for `(x,y) ≠ (0,0)` and `f(0,0) = 0`,
(i) for each fixed `x`, the map `y ↦ f(x,y)` is continuous on `ℝ`;
(ii) for each fixed `y`, the map `x ↦ f(x,y)` is continuous on `ℝ`. -/
#check (continuous_in_each_variable_separateContinuityExample : (∀ x : ℝ, Continuous (fun y : ℝ => separateContinuityExample (x, y))) ∧
      (∀ y : ℝ, Continuous (fun x : ℝ => separateContinuityExample (x, y))))

end Section02
end Chap02
