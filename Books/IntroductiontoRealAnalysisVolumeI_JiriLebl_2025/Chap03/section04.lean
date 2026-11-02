module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import ReasLib.Topology.Order.Interval
public import ReasLib.Topology.UniformSpace.Cauchy
public import ReasLib.Analysis.Real.Sqrt
public import ReasLib.Analysis.Real.UniformContinuity

@[expose] public section

open Filter Topology

section Chap03
section Section04

/-- Definition 3.4.1. A function `f : S → ℝ` is uniformly continuous if for every `ε > 0`
there exists `δ > 0` such that whenever `x, c ∈ S` with `|x - c| < δ`, then
`|f x - f c| < ε`. -/
def book_uniformContinuous (S : Set ℝ) (f : S → ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x c : S, |(x : ℝ) - (c : ℝ)| < δ → |f x - f c| < ε

/-- The book definition of uniform continuity on a subset of `ℝ` is equivalent to the standard
`UniformContinuous` predicate for functions on the subtype. -/
lemma book_uniformContinuous_iff_uniformContinuous {S : Set ℝ} {f : S → ℝ} :
    book_uniformContinuous S f ↔ UniformContinuous f := by
  constructor
  · intro h
    refine (Metric.uniformContinuous_iff).2 ?_
    intro ε hε
    obtain ⟨δ, hδpos, hδ⟩ := h ε hε
    refine ⟨δ, hδpos, ?_⟩
    intro x c hdist
    have hxc : |(x : ℝ) - (c : ℝ)| < δ := by
      simpa [Real.dist_eq] using! hdist
    have hres : |f x - f c| < ε := hδ x c hxc
    simpa [Real.dist_eq] using hres
  · intro h ε hε
    obtain ⟨δ, hδpos, hδ⟩ := (Metric.uniformContinuous_iff).1 h ε hε
    refine ⟨δ, hδpos, ?_⟩
    intro x c hxc
    have hdist : dist x c < δ := by
      simpa [Real.dist_eq] using! hxc
    have hres : dist (f x) (f c) < ε := hδ hdist
    simpa [Real.dist_eq] using hres

/- On `[0, 1]`, the square function satisfies a quantitative increment bound. -/
#check (Real.abs_sq_sub_sq_le_two_abs_sub :
    ∀ {x y : {t // t ∈ Set.Icc (0 : ℝ) 1}},
      |(x : ℝ) ^ 2 - (y : ℝ) ^ 2| ≤ 2 * |(x : ℝ) - (y : ℝ)|)

/- Example 3.4.2. The square function is uniformly continuous on `[0, 1]`. -/
#check (Real.uniformContinuous_sq_on_Icc :
    UniformContinuous (fun x : {x // x ∈ Set.Icc (0 : ℝ) 1} => (x : ℝ) ^ 2))

/- Example 3.4.2. The square function is not uniformly continuous on the real line. -/
#check (Real.not_uniformContinuous_sq :
    ¬ UniformContinuous (fun x : ℝ => x ^ 2))

/- Example 3.4.3. The reciprocal is not uniformly continuous on `(0, 1)`. -/
#check (Real.not_uniformContinuous_inv_on_Ioo :
    ¬ UniformContinuous (fun x : {x // x ∈ Set.Ioo (0 : ℝ) 1} => (x : ℝ)⁻¹))

section
variable {a b : ℝ} {S : Set ℝ}

/- Theorem 3.4.4. Continuity on a closed real interval implies uniform continuity. -/
#check (IsCompact.uniformContinuousOn_of_continuous (s := Set.Icc a b) isCompact_Icc :
    ∀ {f : ℝ → ℝ}, ContinuousOn f (Set.Icc a b) → UniformContinuousOn f (Set.Icc a b))

/- Lemma 3.4.5. A uniformly continuous function maps Cauchy sequences to Cauchy sequences. -/
#check (UniformContinuous.comp_cauchySeq :
    ∀ {f : S → ℝ}, UniformContinuous f →
      ∀ {x : ℕ → S}, CauchySeq x → CauchySeq (fun n => f (x n)))

/- Lemma 3.4.5. The ambient-sequence form retains membership in the domain set. -/
#check (UniformContinuousOn.comp_cauchySeq :
    ∀ {f : ℝ → ℝ}, UniformContinuousOn f S →
      ∀ {x : ℕ → ℝ}, (∀ n, x n ∈ S) → CauchySeq x → CauchySeq (fun n => f (x n)))

/- Every convergent real sequence is Cauchy. -/
#check (Filter.Tendsto.cauchySeq :
    ∀ {x : ℕ → ℝ} {l : ℝ}, Tendsto x atTop (nhds l) → CauchySeq x)

/- The open interval is contained in the closed interval. -/
#check (Set.Ioo_subset_Icc_self :
    Set.Ioo a b ⊆ Set.Icc a b)

/- The inclusion of a nonempty open real interval into its closed interval is dense inducing. -/
#check (isDenseInducing_inclusion_Ioo_Icc :
    a < b → IsDenseInducing (Set.inclusion (Set.Ioo_subset_Icc_self : Set.Ioo a b ⊆ Set.Icc a b)))

/- The interval inclusion is uniform inducing for arbitrary endpoints. -/
#check ((isUniformEmbedding_set_inclusion (Set.Ioo_subset_Icc_self : Set.Ioo a b ⊆ Set.Icc a b)).isUniformInducing :
    IsUniformInducing (Set.inclusion (Set.Ioo_subset_Icc_self : Set.Ioo a b ⊆ Set.Icc a b)))

/- A uniformly continuous function on an open interval extends continuously with both endpoint limits. -/
#check (Real.uniformContinuousOn_extend_to_Icc :
    ∀ {a b : ℝ} {f : ℝ → ℝ}, a < b → UniformContinuousOn f (Set.Ioo a b) →
      ∃ g : ℝ → ℝ,
      ContinuousOn g (Set.Icc a b) ∧
      Set.EqOn g f (Set.Ioo a b) ∧
      Tendsto f (nhdsWithin a (Set.Ioi a)) (nhds (g a)) ∧
      Tendsto f (nhdsWithin b (Set.Iio b)) (nhds (g b)))

/- Proposition 3.4.6. Uniform continuity is equivalent to a continuous extension attaining both one-sided endpoint limits. -/
#check (Real.uniformContinuousOn_Ioo_iff_limits_extend :
    ∀ {a b : ℝ}, a < b → ∀ f : ℝ → ℝ,
      UniformContinuousOn f (Set.Ioo a b) ↔
      ∃ L_a L_b : ℝ,
        Filter.Tendsto f (nhdsWithin a (Set.Ioi a)) (nhds L_a) ∧
        Filter.Tendsto f (nhdsWithin b (Set.Iio b)) (nhds L_b) ∧
        ∃ g : ℝ → ℝ,
          ContinuousOn g (Set.Icc a b) ∧
          (∀ x ∈ Set.Ioo a b, g x = f x) ∧
          g a = L_a ∧ g b = L_b)

end

/-- Definition 3.4.7. A function `f : S → ℝ` is Lipschitz continuous if there exists
`K ∈ ℝ` such that `|f x - f y| ≤ K * |x - y|` for all `x, y ∈ S`. -/
def book_lipschitzOn (S : Set ℝ) (f : S → ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : S, |f x - f y| ≤ K * |(x : ℝ) - (y : ℝ)|

/-- The book definition of Lipschitz continuity on a subset of `ℝ` coincides with the
existence of some `ℝ≥0` Lipschitz constant for the subtype. -/
lemma book_lipschitzOn_iff_lipschitzWith {S : Set ℝ} {f : S → ℝ} :
    book_lipschitzOn S f ↔ ∃ K : NNReal, LipschitzWith K f := by
  constructor
  · rintro ⟨K, hK0, hK⟩
    refine ⟨⟨K, hK0⟩, ?_⟩
    refine LipschitzWith.of_dist_le_mul ?_
    intro x y
    simpa [Real.dist_eq] using! hK x y
  · rintro ⟨K, hK⟩
    refine ⟨(K : ℝ), K.property, ?_⟩
    intro x y
    have h' := (LipschitzWith.dist_le_mul hK x y)
    simpa [Real.dist_eq] using! h'

/-- Proposition 3.4.8. A Lipschitz continuous function is uniformly continuous. -/
lemma uniformContinuous_of_book_lipschitzOn {S : Set ℝ} {f : S → ℝ}
    (hf : book_lipschitzOn S f) : UniformContinuous f := by
  obtain ⟨K, hK⟩ := (book_lipschitzOn_iff_lipschitzWith).1 hf
  exact hK.uniformContinuous

/- Example 3.4.9. The sine function is Lipschitz with constant `1`. -/
#check (Real.lipschitzWith_sin :
    LipschitzWith (1 : NNReal) (fun x : ℝ => Real.sin x))

/- Example 3.4.9. The cosine function is Lipschitz with constant `1`. -/
#check (Real.lipschitzWith_cos :
    LipschitzWith (1 : NNReal) (fun x : ℝ => Real.cos x))

/- For nonnegative `x ≤ y`, square-root increments satisfy the square-root bound. -/
#check (Real.sqrt_sub_le_sqrt_sub :
    ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → Real.sqrt y - Real.sqrt x ≤ Real.sqrt (y - x))

/- For nonnegative inputs, square-root absolute increments satisfy the square-root bound. -/
#check (Real.abs_sqrt_sub_le_sqrt_abs :
    ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → |Real.sqrt x - Real.sqrt y| ≤ Real.sqrt |x - y|)

/-- Example 3.4.10. The square root function `f(x) = √x` is Lipschitz continuous on
`[1, ∞)` with constant `1/2`, as `|√x - √y| ≤ (1/2) |x - y|` for `x, y ≥ 1`. -/
lemma book_lipschitzOn_sqrt_Ici_one :
    book_lipschitzOn (Set.Ici (1 : ℝ)) (fun x : Set.Ici (1 : ℝ) => Real.sqrt x) := by
  exact book_lipschitzOn_iff_lipschitzWith.mpr ⟨1 / 2, Real.lipschitzWith_sqrt_Ici_one⟩

/-- Example 3.4.10. The square root function `g(x) = √x` on `[0, ∞)` is not Lipschitz
continuous; no global constant `K` can satisfy `|√x - √y| ≤ K |x - y|` on the whole domain. -/
lemma not_book_lipschitzOn_sqrt_Ici_zero :
    ¬ book_lipschitzOn (Set.Ici (0 : ℝ)) (fun x : Set.Ici (0 : ℝ) => Real.sqrt x) := by
  intro h
  exact Real.not_exists_lipschitzWith_sqrt_Ici_zero (book_lipschitzOn_iff_lipschitzWith.mp h)

/- Example 3.4.10. Square root is uniformly continuous on the whole nonnegative half-line. -/
#check (Real.uniformContinuous_sqrt_Ici_zero :
    UniformContinuous (fun x : Set.Ici (0 : ℝ) => Real.sqrt x))

end Section04
end Chap03
