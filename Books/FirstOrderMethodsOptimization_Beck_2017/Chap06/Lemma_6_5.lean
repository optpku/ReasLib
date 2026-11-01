module

public import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_2
public import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
public import FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_8
public import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_1
public import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_2
public import ReasLib.Analysis.Optimization.ScalarProximal
public import ReasLib.Optimization.Proximal.Scalar.Linear
public import ReasLib.Optimization.Proximal.Scalar.AbsoluteValue
public import ReasLib.Optimization.Proximal.Scalar.Cubic
public import ReasLib.Optimization.Proximal.Scalar.LogBarrier
public import ReasLib.Optimization.Proximal.Indicator

/- Lemma 6.5: The scalar penalty `x ↦ μ x` on the nonnegative ray and `∞` on the negative ray. -/
#check (_root_.nonnegative_linear_penalty :
    ∀ (mu : ℝ),
    ℝ → EReal)

/- Lemma 6.5: Evaluating the nonnegative linear penalty gives its piecewise finite/`∞` formula. -/
#check (_root_.nonnegative_linear_penalty_apply :
    ∀ (mu x : ℝ),
    nonnegative_linear_penalty mu x =
      if 0 ≤ x then ((mu * x : ℝ) : EReal) else ⊤)

/- Lemma 6.5: The nonnegative linear penalty is proper: it never equals `-∞` and it is finite at `0`. -/
#check (_root_.isProper_nonnegative_linear_penalty :
    ∀ (mu : ℝ),
    IsProperExtendedRealFunction (nonnegative_linear_penalty mu))

/- Lemma 6.5: The scalar penalty `x ↦ λ |x|`. -/
#check (_root_.absolute_value_penalty :
    ∀ (lam : ℝ),
    ℝ → EReal)

/- Lemma 6.5: Evaluating the absolute-value penalty gives the scalar value `λ |x|`. -/
#check (_root_.absolute_value_penalty_apply :
    ∀ (lam x : ℝ),
    absolute_value_penalty lam x = ((lam * |x| : ℝ) : EReal))

/- Lemma 6.5: The scalar penalty `x ↦ λ x^3` on the nonnegative ray and `∞` on the negative ray. -/
#check (_root_.nonnegative_cubic_penalty :
    ∀ (lam : ℝ),
    ℝ → EReal)

/- Lemma 6.5: Evaluating the nonnegative cubic penalty gives its piecewise finite/`∞` formula. -/
#check (_root_.nonnegative_cubic_penalty_apply :
    ∀ (lam x : ℝ),
    nonnegative_cubic_penalty lam x =
      if 0 ≤ x then ((lam * x ^ 3 : ℝ) : EReal) else ⊤)

/- Lemma 6.5: The nonnegative cubic penalty is proper: it never equals `-∞` and it is finite at `0`. -/
#check (_root_.isProper_nonnegative_cubic_penalty :
    ∀ (lam : ℝ),
    IsProperExtendedRealFunction (nonnegative_cubic_penalty lam))

/- Lemma 6.5: Helper for Lemma 6.5: the positive cubic prox candidate satisfies the first-order quadratic
equation `3 λ r² + r - x = 0`. -/
#check (_root_.nonnegative_cubic_candidate_root_eq :
    ∀ (lam x : ℝ) (hlam : 0 < lam) (hx : 0 < x),
    3 * lam * (((-1 + Real.sqrt (1 + 12 * lam * x)) / (6 * lam)) ^ 2) +
        ((-1 + Real.sqrt (1 + 12 * lam * x)) / (6 * lam)) - x = 0)

/- Lemma 6.5: Helper for Lemma 6.5: once `r` solves `3 λ r² + r - x = 0`, the cubic proximal objective gap
factors into a square times a nonnegative coefficient. -/
#check (_root_.nonnegative_cubic_objective_gap :
    ∀ (lam x r u : ℝ) (hroot : 3 * lam * r ^ 2 + r - x = 0),
    lam * u ^ 3 + (1 / 2 : ℝ) * (u - x) ^ 2 -
        (lam * r ^ 3 + (1 / 2 : ℝ) * (r - x) ^ 2) =
      (u - r) ^ 2 * (lam * (u + 2 * r) + 1 / 2))

/- Lemma 6.5: Helper for Lemma 6.5: the log-barrier prox candidate is strictly positive. -/
#check (_root_.scalar_log_barrier_candidate_pos :
    ∀ (lam x : ℝ) (hlam : 0 < lam),
    0 < (x + Real.sqrt (x ^ 2 + 4 * lam)) / 2)

/- Lemma 6.5: Helper for Lemma 6.5: the log-barrier prox candidate satisfies `r² - x r - λ = 0`. -/
#check (_root_.scalar_log_barrier_candidate_root_eq :
    ∀ (lam x : ℝ) (hlam : 0 < lam),
    ((x + Real.sqrt (x ^ 2 + 4 * lam)) / 2) ^ 2 -
        x * ((x + Real.sqrt (x ^ 2 + 4 * lam)) / 2) - lam = 0)

/- Lemma 6.5: Helper for Lemma 6.5: if `r² - x r - λ = 0`, then the log-barrier proximal objective gap is
the sum of the standard `t - 1 - log t` term and a square term. -/
#check (_root_.scalar_log_barrier_objective_gap :
    ∀ (lam x r u : ℝ) (hroot : r ^ 2 - x * r - lam = 0) (hu : 0 < u) (hr : 0 < r),
    -lam * Real.log u + (1 / 2 : ℝ) * (u - x) ^ 2 -
        (-lam * Real.log r + (1 / 2 : ℝ) * (r - x) ^ 2) =
      lam * ((u / r) - 1 - Real.log (u / r)) + (1 / 2 : ℝ) * (u - r) ^ 2)

/- Lemma 6.5 (1): for the penalty `g₁(x) = μ x` on `[0, ∞)` and `∞` on `(-∞, 0)`, the proximal
mapping is the singleton `{(x - μ)⁺}`. -/
#check (_root_.prox_nonnegative_linear_penalty_eq_singleton_posPart_sub :
    ∀ (mu x : ℝ),
    prox[nonnegative_linear_penalty mu] x = {(x - mu)⁺})

/- Lemma 6.5: Helper for Lemma 6.5: on the branch `x > λ`, the absolute-value proximal objective gap at the
soft-threshold candidate `x - λ` splits into a square term plus the nonnegative defect
`λ (|u| - u)`. -/
#check (_root_.absolute_value_penalty_objective_gap_pos :
    ∀ (lam x u : ℝ) (hx : lam < x),
    lam * |u| + (1 / 2 : ℝ) * (u - x) ^ 2 -
        (lam * |x - lam| + (1 / 2 : ℝ) * ((x - lam) - x) ^ 2) =
      (1 / 2 : ℝ) * (u - (x - lam)) ^ 2 + lam * (|u| - u))

/- Lemma 6.5: Helper for Lemma 6.5: on the middle branch `|x| ≤ λ`, the objective gap from the candidate
`0` is the sum of the quadratic term `(1/2) u²` and the linear remainder `λ |u| - x u`. -/
#check (_root_.absolute_value_penalty_objective_gap_mid :
    ∀ (lam x u : ℝ),
    lam * |u| + (1 / 2 : ℝ) * (u - x) ^ 2 -
        (lam * |(0 : ℝ)| + (1 / 2 : ℝ) * ((0 : ℝ) - x) ^ 2) =
      (1 / 2 : ℝ) * u ^ 2 + lam * |u| - x * u)

/- Lemma 6.5: Helper for Lemma 6.5: on the branch `x < -λ`, the absolute-value proximal objective gap at the
soft-threshold candidate `x + λ` splits into a square term plus the nonnegative defect
`λ (|u| + u)`. -/
#check (_root_.absolute_value_penalty_objective_gap_neg :
    ∀ (lam x u : ℝ) (hx : x < -lam),
    lam * |u| + (1 / 2 : ℝ) * (u - x) ^ 2 -
        (lam * |x + lam| + (1 / 2 : ℝ) * ((x + lam) - x) ^ 2) =
      (1 / 2 : ℝ) * (u - (x + lam)) ^ 2 + lam * (|u| + u))

/- Lemma 6.5 (2): for the penalty `g₂(x) = λ |x|` with `0 ≤ λ`, the proximal mapping is the
singleton `{𝒯[λ] x}`, equivalently the usual soft-thresholding piecewise formula. -/
#check (_root_.prox_absolute_value_penalty_eq_singleton_soft_thresholding :
    ∀ (lam : ℝ) (hlam : 0 ≤ lam) (x : ℝ),
    prox[absolute_value_penalty lam] x = {𝒯[lam] x})

/- Lemma 6.5 (3): for the penalty `g₃(x) = λ x^3` on `[0, ∞)` and `∞` on `(-∞, 0)`, with
`0 < λ`, the proximal mapping is `0` on `(-∞, 0]` and otherwise the positive quadratic root
`(-1 + √(1 + 12 λ x)) / (6 λ)`. -/
#check (_root_.prox_nonnegative_cubic_penalty_eq_singleton :
    ∀ (lam : ℝ) (hlam : 0 < lam) (x : ℝ),
    prox[nonnegative_cubic_penalty lam] x =
      {if 0 < x then (-1 + Real.sqrt (1 + 12 * lam * x)) / (6 * lam) else 0})

/- Lemma 6.5 (4): for the positive-ray scaling of the Chapter 4 owner `negative_log_barrier`,
namely `g₄(x) = -λ log x` on `(0, ∞)` and `∞` on `(-∞, 0]`, with `0 < λ`, the proximal mapping is
the singleton `{(x + √(x^2 + 4 λ)) / 2}`. -/
#check (_root_.prox_scalar_log_barrier_penalty_eq_singleton :
    ∀ (lam : ℝ) (hlam : 0 < lam) (x : ℝ),
    prox[(lam : EReal) • negative_log_barrier] x =
      {(x + Real.sqrt (x ^ 2 + 4 * lam)) / 2})

/- Lemma 6.5: Helper for Lemma 6.5: in the finite-`η` branch, the Chapter 2 feasibility condition
`0 ≤ y ∧ (y : EReal) ≤ η` is exactly membership in the real interval `[0, η.toReal]`. -/
#check (_root_.nonnegative_interval_mem_iff_mem_Icc_toReal :
    ∀ (eta : ENNReal) (hfin : eta ≠ ⊤) (y : ℝ),
    (0 ≤ y ∧ (y : EReal) ≤ (eta : EReal)) ↔ y ∈ Set.Icc 0 eta.toReal)

/- Lemma 6.5: Helper for Lemma 6.5: projection onto a closed interval minimizes the squared distance to the
base point. -/
#check (_root_.nonnegative_interval_projection_gap :
    ∀ (b x u : ℝ) (hb : 0 ≤ b) (hu : u ∈ Set.Icc 0 b),
    ((((Set.projIcc 0 b hb x : Set.Icc 0 b) : ℝ) - x) ^ 2) ≤ (u - x) ^ 2)

/- Lemma 6.5: Helper for Lemma 6.5: equality in the interval projection distance comparison forces the point
to equal the projection itself. -/
#check (_root_.nonnegative_interval_projection_eq_of_sq_eq :
    ∀ (b x u : ℝ) (hb : 0 ≤ b) (hu : u ∈ Set.Icc 0 b)
    (heq :
      (u - x) ^ 2 = ((((Set.projIcc 0 b hb x : Set.Icc 0 b) : ℝ) - x) ^ 2)),
    u = ((Set.projIcc 0 b hb x : Set.Icc 0 b) : ℝ))

/- Lemma 6.5: Helper for Lemma 6.5: projection onto the nonnegative ray minimizes the squared distance to
the base point. -/
#check (_root_.nonnegative_ray_projection_gap :
    ∀ (x u : ℝ) (hu : 0 ≤ u),
    ((max x 0 - x) ^ 2) ≤ (u - x) ^ 2)

/- Lemma 6.5: Helper for Lemma 6.5: equality in the nonnegative-ray projection distance comparison forces
the point to equal the projection itself. -/
#check (_root_.nonnegative_ray_projection_eq_of_sq_eq :
    ∀ (x u : ℝ) (hu : 0 ≤ u) (heq : (u - x) ^ 2 = (max x 0 - x) ^ 2),
    u = max x 0)

/- Lemma 6.5 (5): for the Chapter 2 indicator of the interval `[0, η]`, with `η ∈ [0, ∞]`, the
proximal mapping is the singleton given by truncation to the interval: `min (max x 0) η` in the
finite case and `max x 0` when `η = ∞`. -/
#check (_root_.prox_nonnegative_interval_indicator_eq_singleton :
    ∀ (eta : ENNReal) (x : ℝ),
    prox[extendedIndicator {y : ℝ | 0 ≤ y ∧ (y : EReal) ≤ (eta : EReal)}] x =
      {if htop : eta = ⊤ then max x 0 else min (max x 0) eta.toReal})
