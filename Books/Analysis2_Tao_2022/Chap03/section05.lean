module

public import ReasLib.Algebra.BigOperators.FiniteSum
public import ReasLib.Analysis.Normed.BoundedFunction
public import ReasLib.Analysis.Normed.FunctionSeries
public import ReasLib.Analysis.SpecificLimits.GeometricSeries
public import Mathlib.Tactic

@[expose] public section

section Chap03
section Section05

section
variable {X : Type*} {N : ℕ}

/- Definition 3.8: (Finite sum of real-valued functions) Let (X,d_X) be a metric
space and let f^{(1)},...,f^{(N)} : X -> Real. The finite sum sum_{i=1}^N f^{(i)} :
X -> Real is defined by (sum_{i=1}^N f^{(i)})(x) = sum_{i=1}^N f^{(i)}(x). -/
#check (finite_sum_objective : (Fin N → X → ℝ) → X → ℝ)

end

/-- The family of three functions `x`, `x^2`, and `x^3` indexed by `Fin 3`. -/
def example351_fi : Fin 3 → ℝ → ℝ :=
  ![(fun x : ℝ => x), (fun x : ℝ => x ^ 2), (fun x : ℝ => x ^ 3)]

/-- Example 3.5.1: Let `f^{(1)}(x) = x`, `f^{(2)}(x) = x^2`, and `f^{(3)}(x) = x^3`.
Define `f := ∑_{i=1}^3 f^{(i)}`, so that `f(x) = x + x^2 + x^3`. -/
def example351_f : ℝ → ℝ :=
  finite_sum_objective example351_fi

/-- The finite sum of `example351_fi` evaluates to `x + x^2 + x^3`. -/
lemma example351_f_apply (x : ℝ) :
    example351_f x = x + x ^ 2 + x ^ 3 := by
  simp [example351_f, example351_fi, Fin.sum_univ_three]

section
variable {X Y : Type*} [Nonempty X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}

/- Text 3.5.2: [Finite sums of bounded functions are bounded] Let `X` be a nonempty set and
let `(Y, d_Y)` be a metric space, with `Y` a normed vector space and `d_Y(u,v)=‖u-v‖`.
If `f^{(1)}, …, f^{(n)} ∈ B(X → Y)`, then the pointwise sum
`f(x)=∑_{i=1}^n f^{(i)}(x)` is bounded, hence `f ∈ B(X → Y)`. -/
#check (ReasLib.finiteSum_boundedFunctions :
  ∀ (f : Fin n → X → Y),
    (∀ i, ∃ y0 : Y, ∃ M : ℝ, ∀ x : X, dist (f i x) y0 ≤ M) →
    ∃ y0 : Y, ∃ M : ℝ, ∀ x : X, dist (Finset.univ.sum (fun i => f i x)) y0 ≤ M)

end

section
variable {X Y : Type*} [MetricSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}

/- Text 3.5.3: [Finite sums of continuous functions are continuous] Let `(X, d_X)` be a metric
space and let `Y` be a normed vector space (with its metric). If
`f^{(1)}, …, f^{(n)} : X → Y` are continuous, then `f := ∑_{i=1}^n f^{(i)}` is continuous. -/
#check (continuous_finsetSum : ∀ {f : Fin n → X → Y} (s : Finset (Fin n)),
  (∀ i ∈ s, Continuous (f i)) → Continuous (fun x => ∑ i ∈ s, f i x))

end

section
variable {X : Type*} [MetricSpace X]

#check (ReasLib.SeriesConvergenceMode : Type)
#check (ReasLib.seriesPartialSum : (ℕ → X → ℝ) → ℕ → X → ℝ)

/- Definition 3.9: [Infinite series of functions] Let `(X,d_X)` be a metric space and let
`(f^{(n)})_{n≥1}` be functions `f^{(n)} : X → ℝ`, with partial sums
`S_N(x) = ∑_{n=1}^N f^{(n)}(x)`. Let `f : X → ℝ`. (i) The series `∑_{n=1}^∞ f^{(n)}`
converges pointwise to `f` on `X` if for every `x ∈ X`, `lim_{N→∞} S_N(x) = f(x)`.
(ii) The series converges uniformly to `f` on `X` if `S_N → f` uniformly on `X`, i.e.
`lim_{N→∞} sup_{x∈X} |S_N(x) - f(x)| = 0`. -/
#check (ReasLib.seriesConverges :
  (ℕ → X → ℝ) → (X → ℝ) → ReasLib.SeriesConvergenceMode → Prop)

end

section
variable {X : Type*}

#check (ReasLib.IsBoundedRealFunction : (X → ℝ) → Prop)

/- Definition 3.10: [Sup norm] Let `X` be a set and let `f : X → ℝ` be bounded.
The sup norm (uniform norm) is `‖f‖∞ = sup { |f(x)| : x ∈ X }`, and if `X = ∅`
then `‖f‖∞ = 0`. -/
#check (ReasLib.supNorm : {f : X → ℝ // ReasLib.IsBoundedRealFunction f} → ℝ)

end

section
variable {X : Type*} [Nonempty X]

/- Text 3.5.4: [Finiteness and nonnegativity of the sup norm] Let `X` be a nonempty
set and let `f : X → ℝ` be bounded. Define `‖f‖∞ := sup_{x∈X} |f(x)|`. Then
`‖f‖∞ ∈ [0,∞)`, in particular it is finite and nonnegative. -/
#check (ReasLib.supNorm_nonneg :
  ∀ f : {f : X → ℝ // ReasLib.IsBoundedRealFunction f}, 0 ≤ ReasLib.supNorm f)

end

section
variable {X : Type*} [MetricSpace X]

/- Theorem 3.5: [Weierstrass M-test] Let `(X,d)` be a metric space and let
`(f^{(n)})` be a sequence of bounded real-valued continuous functions on `X`.
Assume the series `∑ ‖f^{(n)}‖∞` converges. Then the series of functions
`∑ f^{(n)}` converges uniformly on `X` to a function `f : X → ℝ`, and `f` is
continuous on `X`. -/
#check (ReasLib.weierstrass_M_test : ∀ (f : ℕ → X → ℝ),
  (∀ n, Continuous (f n)) → ∀ (hbounded : ∀ n, ReasLib.IsBoundedRealFunction (f n)),
  Summable (fun n => ReasLib.supNorm ⟨f n, hbounded n⟩) →
    ∃ g : X → ℝ, ReasLib.seriesConverges f g ReasLib.SeriesConvergenceMode.uniform ∧
      Continuous g)

end

/- Example 3.5.2: Pointwise but not uniform convergence of a geometric series.
For `f^{(n)}(x) = x^n` on `(-1,1)`, the series converges pointwise to `x/(1-x)`,
but the convergence is not uniform on `(-1,1)`. -/
#check (ReasLib.geometricSeries_pointwise_not_uniform :
  ReasLib.seriesConverges ReasLib.geometricSeriesTermOnIoo ReasLib.geometricSeriesSumOnIoo
      ReasLib.SeriesConvergenceMode.pointwise ∧
    ¬ ReasLib.seriesConverges ReasLib.geometricSeriesTermOnIoo ReasLib.geometricSeriesSumOnIoo
      ReasLib.SeriesConvergenceMode.uniform)

section
variable {X : Type*} [MetricSpace X] (f : ℕ → X → ℝ) (g : X → ℝ)

/- Proposition 3.17: If a series of functions converges uniformly to `f` on `X`,
then it converges pointwise to `f` on `X`. -/
#check (TendstoUniformly.tendsto_at :
  ReasLib.seriesConverges f g ReasLib.SeriesConvergenceMode.uniform →
    ReasLib.seriesConverges f g ReasLib.SeriesConvergenceMode.pointwise)

end

/-- The interval `(-2,1)` as a subtype of `ℝ`. -/
def example356_X : Type := {x : ℝ // x ∈ Set.Ioo (-2 : ℝ) 1}

/-- The function `x ↦ 2x` on `(-2,1)`. -/
def example356_f : example356_X → ℝ :=
  fun x => 2 * x.1

/-- The function `x ↦ 2x` on `(-2,1)` is bounded. -/
lemma example356_f_bounded : ReasLib.IsBoundedRealFunction example356_f := by
  refine ⟨4, by norm_num, ?_⟩
  intro x
  have hx_lower : (-2 : ℝ) ≤ x.1 := le_of_lt x.2.1
  have hx_upper : x.1 ≤ 2 := by
    linarith [x.2.2]
  have hx_abs_le_two : |x.1| ≤ 2 :=
    (abs_le).2 ⟨hx_lower, hx_upper⟩
  calc
    |example356_f x| = |(2 : ℝ) * x.1| := by rfl
    _ = |(2 : ℝ)| * |x.1| := by
      rw [abs_mul]
    _ ≤ |(2 : ℝ)| * 2 :=
      mul_le_mul_of_nonneg_left hx_abs_le_two (abs_nonneg (2 : ℝ))
    _ = 4 := by norm_num

/-- The bounded function `x ↦ 2x` on `(-2,1)` packaged for `ReasLib.supNorm`. -/
def example356_f_boundedSubtype : {f : example356_X → ℝ // ReasLib.IsBoundedRealFunction f} :=
  ⟨example356_f, example356_f_bounded⟩

/-- Pointwise bound for `|2x|` on `(-2,1)`. -/
private lemma example356_abs_value_le_four (x : example356_X) :
    |example356_f x| ≤ 4 := by
  have hx_lower : (-2 : ℝ) ≤ x.1 := le_of_lt x.2.1
  have hx_upper : x.1 ≤ 2 := by
    linarith [x.2.2]
  have hx_abs_le_two : |x.1| ≤ 2 :=
    (abs_le).2 ⟨hx_lower, hx_upper⟩
  calc
    |example356_f x| = |(2 : ℝ) * x.1| := by rfl
    _ = |(2 : ℝ)| * |x.1| := by rw [abs_mul]
    _ ≤ |(2 : ℝ)| * 2 :=
      mul_le_mul_of_nonneg_left hx_abs_le_two (abs_nonneg (2 : ℝ))
    _ = 4 := by norm_num

/-- A canonical point near `-2` that still lies in `(-2,1)`. -/
private lemma example356_delta_point_mem_Ioo (a : ℝ) (ha : a < 4) :
    let δ : ℝ := min ((4 - a) / 4) 1
    (-2 + δ) ∈ Set.Ioo (-2 : ℝ) 1 := by
  dsimp
  have hratio_pos : 0 < (4 - a) / 4 := by
    nlinarith
  have hδ_pos : 0 < min ((4 - a) / 4) 1 := by
    exact lt_min hratio_pos (by norm_num)
  have hδ_le_one : min ((4 - a) / 4) 1 ≤ 1 := by
    exact min_le_right _ _
  constructor
  · linarith
  · linarith

/-- Any level strictly below `4` is exceeded by `|2x|` at some point of `(-2,1)`. -/
private lemma example356_exists_abs_gt_of_lt_four (a : ℝ) (ha : a < 4) :
    ∃ x : example356_X, a < |example356_f x| := by
  let δ : ℝ := min ((4 - a) / 4) 1
  have hδ_le_one : δ ≤ 1 := by
    dsimp [δ]
    exact min_le_right _ _
  have hx_mem : (-2 + δ) ∈ Set.Ioo (-2 : ℝ) 1 := by
    simpa [δ] using example356_delta_point_mem_Ioo a ha
  let x : example356_X := ⟨-2 + δ, hx_mem⟩
  have hx_nonpos : -2 + δ ≤ 0 := by
    linarith [hδ_le_one]
  have hmul_nonpos : (2 : ℝ) * (-2 + δ) ≤ 0 := by
    nlinarith [hx_nonpos]
  have h_abs_eq : |example356_f x| = 4 - 2 * δ := by
    calc
      |example356_f x| = |(2 : ℝ) * (-2 + δ)| := by rfl
      _ = -((2 : ℝ) * (-2 + δ)) := by rw [abs_of_nonpos hmul_nonpos]
      _ = 4 - 2 * δ := by ring
  have hδ_le_ratio : δ ≤ (4 - a) / 4 := by
    dsimp [δ]
    exact min_le_left _ _
  have hratio_le : 2 + a / 2 ≤ 4 - 2 * δ := by
    have haux : 4 - 2 * ((4 - a) / 4) ≤ 4 - 2 * δ := by
      nlinarith [hδ_le_ratio]
    have haux' : 2 + a / 2 = 4 - 2 * ((4 - a) / 4) := by
      ring
    linarith
  have ha_lt_mid : a < 2 + a / 2 := by
    linarith [ha]
  refine ⟨x, ?_⟩
  rw [h_abs_eq]
  linarith

/-- Upper bound `‖x ↦ 2x‖∞ ≤ 4` on `(-2,1)`. -/
private lemma example356_supNorm_le_four :
    ReasLib.supNorm example356_f_boundedSubtype ≤ 4 := by
  have hx0_mem : (0 : ℝ) ∈ Set.Ioo (-2 : ℝ) 1 := by
    constructor <;> norm_num
  let x0 : example356_X := ⟨0, hx0_mem⟩
  have hne :
      (Set.range fun x : example356_X => |example356_f x|).Nonempty := by
    exact ⟨|example356_f x0|, ⟨x0, rfl⟩⟩
  have hupper :
      ∀ y ∈ Set.range (fun x : example356_X => |example356_f x|), y ≤ 4 := by
    intro y hy
    rcases hy with ⟨x, rfl⟩
    exact example356_abs_value_le_four x
  have hle :
      sSup (Set.range fun x : example356_X => |example356_f x|) ≤ 4 :=
    csSup_le hne hupper
  simpa [ReasLib.supNorm, example356_f_boundedSubtype] using hle

/-- Example 3.5.6: (Computing the sup norm) For `X = (-2,1)` and `f(x) = 2x`,
the sup norm `‖f‖∞ = sup_{x∈X} |f(x)|` equals `4`. -/
theorem example356_supNorm_eq :
    ReasLib.supNorm example356_f_boundedSubtype = 4 := by
  refine le_antisymm example356_supNorm_le_four ?_
  by_contra hlt
  have hlt' : ReasLib.supNorm example356_f_boundedSubtype < 4 :=
    lt_of_not_ge hlt
  rcases example356_exists_abs_gt_of_lt_four
      (ReasLib.supNorm example356_f_boundedSubtype) hlt' with ⟨x, hxgt⟩
  have hxsup : |example356_f x| ≤ ReasLib.supNorm example356_f_boundedSubtype :=
    ReasLib.abs_le_supNorm example356_f_boundedSubtype x
  exact (not_lt_of_ge hxsup) hxgt

/-- Example 3.5.8: [Uniform convergence on `[-r,r]` for a geometric series] Let `0 < r < 1`
and define `f^{(n)}(x) = x^n` on `[-r,r]`. Each `f^{(n)}` is continuous and bounded,
with sup norm `‖f^{(n)}‖∞ = r^n`. The series `∑ f^{(n)}` converges uniformly on `[-r,r]`
to `x/(1-x)`, and `∑ x^n` is pointwise but not uniformly convergent on `(-1,1)`. -/
theorem example358_uniform_convergence_geometric_on_Icc {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (∀ n, Continuous (ReasLib.geometricSeriesTermOnIcc r n)) ∧
    (∀ n, ReasLib.IsBoundedRealFunction (ReasLib.geometricSeriesTermOnIcc r n)) ∧
    (∀ n, ∃ h : ReasLib.IsBoundedRealFunction (ReasLib.geometricSeriesTermOnIcc r n),
      ReasLib.supNorm ⟨ReasLib.geometricSeriesTermOnIcc r n, h⟩ = r ^ n) ∧
    ReasLib.seriesConverges (ReasLib.geometricSeriesTermOnIcc r) (ReasLib.geometricSeriesSumOnIcc r)
      ReasLib.SeriesConvergenceMode.uniform ∧
    Continuous (ReasLib.geometricSeriesSumOnIcc r) ∧
    (ReasLib.seriesConverges ReasLib.geometricSeriesTermOnIoo ReasLib.geometricSeriesSumOnIoo
        ReasLib.SeriesConvergenceMode.pointwise ∧
      ¬ ReasLib.seriesConverges ReasLib.geometricSeriesTermOnIoo ReasLib.geometricSeriesSumOnIoo
        ReasLib.SeriesConvergenceMode.uniform) := by
  obtain ⟨hcont, hbounded, hsup, hseries, hcontg⟩ :=
    ReasLib.geometricSeries_uniform_on_Icc hr0 hr1
  exact ⟨hcont, hbounded, hsup, hseries, hcontg,
    ReasLib.geometricSeries_pointwise_not_uniform⟩

end Section05
end Chap03
