module

public import ReasLib.Analysis.SpecialFunctions.Trigonometric
public import ReasLib.Analysis.SpecificLimits.FunctionSequences
public import ReasLib.Analysis.Normed.SupNormOn

@[expose] public section Chap06
section Section01

universe u

open Filter
open scoped Topology BigOperators

/-- Definition 6.1.1: A sequence of functions `fₙ : S → ℝ` converges pointwise
to `f : S → ℝ` if for every `x ∈ S`, the real sequence `fₙ x` converges to
`f x` (this is the default meaning of "converges" for sequences of functions
unless specified otherwise). -/
def pointwiseConverges {S : Type u} (f : ℕ → S → ℝ) (g : S → ℝ) : Prop :=
  ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))

/-- Proposition 6.1.5: A sequence of functions `fₙ : S → ℝ` converges
pointwise to `f : S → ℝ` if and only if for every `x ∈ S` and every `ε > 0`
there exists `N` such that `|fₙ x - f x| < ε` for all `n ≥ N`. -/
theorem pointwiseConverges_iff_abs_sub_lt {S : Type u} (f : ℕ → S → ℝ)
    (g : S → ℝ) :
    pointwiseConverges f g ↔
      ∀ x : S, ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, |f n x - g x| < ε := by
  unfold pointwiseConverges
  constructor
  · intro h x ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (h x) ε hε
    refine ⟨N, ?_⟩
    intro n hn
    simpa [Real.dist_eq] using hN n hn
  · intro h x
    refine Metric.tendsto_atTop.2 ?_
    intro ε hε
    obtain ⟨N, hN⟩ := h x ε hε
    refine ⟨N, ?_⟩
    intro n hn
    simpa [Real.dist_eq] using hN n hn

/- Example 6.1.2: On `[-1,1]`, the sequence `fₙ x := x^(2 n)` converges
pointwise to the function that is `1` at `x = -1` and `x = 1`, and `0`
everywhere else in the closed interval. Outside `[-1,1]` the powers
`x^(2 n)` do not converge. -/
#check (Real.tendsto_pow_even_on_Icc_neg_one_one : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      Tendsto (fun n : ℕ => x ^ (2 * n)) atTop
        (𝓝 (if x = 1 ∨ x = -1 then (1 : ℝ) else 0)))

/-- Example 6.1.3: For `x ∈ (-1, 1)` the partial sums of the geometric series
`fₙ(x) = \sum_{k=0}^n x^k` converge to `1 / (1 - x)`, so the function
`\sum_{k=0}^\infty x^k` is defined on `(-1, 1)` as this limit. -/
lemma tendsto_partialSums_geometric_of_abs_lt_one :
    ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      Tendsto (fun n : ℕ =>
        Finset.sum (Finset.range (n + 1)) (fun k => x ^ k)) atTop
        (𝓝 (1 / (1 - x))) := by
  intro x hx
  have hx_abs : |x| < 1 := (abs_lt).2 ⟨hx.1, hx.2⟩
  have hx_norm : ‖x‖ < 1 := by
    simpa [Real.norm_eq_abs] using hx_abs
  have hsum : HasSum (fun n : ℕ => x ^ n) (1 - x)⁻¹ :=
    hasSum_geometric_of_norm_lt_one hx_norm
  have hlim :
      Tendsto (fun n : ℕ => Finset.sum (Finset.range n) (fun k => x ^ k)) atTop
        (𝓝 (1 - x)⁻¹) :=
    hsum.tendsto_sum_nat
  have hlim' :
      Tendsto (fun n : ℕ =>
        Finset.sum (Finset.range (n + 1)) (fun k => x ^ k)) atTop
        (𝓝 (1 - x)⁻¹) := by
    simpa using
      (tendsto_add_atTop_iff_nat
        (f := fun n : ℕ => Finset.sum (Finset.range n) (fun k => x ^ k))
        (k := 1)).2 hlim
  simpa [one_div] using hlim'

/-- Example 6.1.4: The sequence of functions `fₙ(x) = \sin (n x)` does not
converge pointwise to any function on any interval, even though it converges
at isolated points such as `x = 0` or `x = π`. -/
lemma tendsto_sin_nat_mul_zero :
    Tendsto (fun n : ℕ => Real.sin ((n : ℝ) * 0)) atTop (𝓝 0) := by
  simp [mul_zero]

/- A concrete convergent point for `fₙ(x) = \sin (n x)` is `x = π`, where
the sequence is constantly zero. -/
#check (Real.tendsto_sin_pi_mul_nat : Tendsto (fun n : ℕ => Real.sin (Real.pi * (n : ℝ))) atTop (𝓝 0))

/- In any nontrivial interval, we can choose `x` with `x / (2π)` irrational. -/
#check (Real.exists_irrational_div_two_pi_in_Icc : ∀ {a b : ℝ}, a < b → ∃ x ∈ Set.Icc a b, Irrational (x / (2 * Real.pi)))

#check (Real.not_tendsto_sin_nat_mul_of_irrational : ∀ {x : ℝ}, Irrational (x / (2 * Real.pi)) → ¬ ∃ l : ℝ, Tendsto (fun n : ℕ => Real.sin ((n : ℝ) * x)) atTop (𝓝 l))

/- For any interval `[a, b]` there is a point where the sequence
`fₙ(x) = \sin (n x)` fails to converge. -/
#check (Real.exists_nonconvergent_sin_nat_mul : ∀ (a b : ℝ), a < b → ∃ x ∈ Set.Icc a b,
      ¬ ∃ l : ℝ, Tendsto (fun n : ℕ => Real.sin ((n : ℝ) * x)) atTop (𝓝 l))

/-- Definition 6.1.6: A sequence of functions `fₙ : S → ℝ` converges uniformly
to `f : S → ℝ` if for every `ε > 0` there exists `N` such that for all `n ≥ N`
and all `x ∈ S`, we have `|fₙ x - f x| < ε`. -/
def uniformConverges {S : Type u} (f : ℕ → S → ℝ) (g : S → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ x : S, |f n x - g x| < ε

/-- The epsilon definition of uniform convergence agrees with canonical uniform convergence. -/
theorem uniformConverges_iff_tendstoUniformly {S : Type u}
    (f : ℕ → S → ℝ) (g : S → ℝ) :
    uniformConverges f g ↔ TendstoUniformly f g atTop := by
  rw [Metric.tendstoUniformly_iff]
  simp only [uniformConverges, eventually_atTop, Real.dist_eq, abs_sub_comm]

/- Proposition 6.1.7: If a sequence of functions `fₙ : S → ℝ` converges
uniformly to `f : S → ℝ`, then it converges pointwise to `f`.
Via `uniformConverges_iff_tendstoUniformly`, the conclusion below is exactly
the condition defining `pointwiseConverges`. -/
#check (TendstoUniformly.tendsto_at : ∀ {S : Type u} {f : ℕ → S → ℝ} {g : S → ℝ},
  TendstoUniformly f g atTop → ∀ x : S, Tendsto (fun n => f n x) atTop (𝓝 (g x)))

/- Example 6.1.8: The sequence of even powers `fₙ(x) = x^(2 n)` converges
pointwise on `[-1,1]` to the function that is `1` at the endpoints and `0`
elsewhere, but this convergence is not uniform on the whole interval. -/
#check (Real.not_tendstoUniformly_pow_even_on_Icc_neg_one_one : ¬ TendstoUniformly
      (fun n : ℕ => fun x : {x // x ∈ Set.Icc (-1 : ℝ) 1} => (x : ℝ) ^ (2 * n))
      (fun x : {x // x ∈ Set.Icc (-1 : ℝ) 1} =>
        if (x : ℝ) = 1 ∨ (x : ℝ) = -1 then (1 : ℝ) else 0) atTop)

/- Example 6.1.8 (continued): If we restrict to `[-a, a]` with `0 < a < 1`,
then the even powers `fₙ(x) = x^(2 n)` converge uniformly to `0` on that
smaller interval. -/
#check (Real.tendstoUniformly_pow_even_on_Icc : ∀ {a : ℝ}, 0 < a → a < 1 → TendstoUniformly
      (fun n : ℕ => fun x : {x // x ∈ Set.Icc (-a : ℝ) a} => (x : ℝ) ^ (2 * n))
      (fun _ => 0) atTop)

/- Definition 6.1.9: For a bounded function `f : S → ℝ`, the uniform norm
is the supremum of the absolute value of `f` over the set `S`; this coincides
with the usual sup (or infinity) norm. -/
#check (supNormOn_def : ∀ {S : Type u} (A : Set S) (f : S → ℝ),
  supNormOn A f = sSup ((fun x => |f x|) '' A))

/- Proposition 6.1.10: A sequence of bounded functions `fₙ : S → ℝ`
converges uniformly to `f : S → ℝ` if and only if the uniform norms of the
difference `fₙ - f` converge to `0`. -/
#check (tendstoUniformly_iff_supNormOn_tendsto_zero : ∀ {S : Type u} (f : ℕ → S → ℝ) (g : S → ℝ),
  (∀ n, BddAbove ((fun x => |f n x - g x|) '' (Set.univ : Set S))) →
  (TendstoUniformly f g atTop ↔
    Tendsto (fun n => supNormOn (Set.univ : Set S) (fun x => f n x - g x)) atTop (𝓝 0)))

/- Example 6.1.11: For `fₙ(x) = (n x + \sin (n x^2)) / n` on `[0,1]`,
the sequence converges uniformly to the identity function `x ↦ x`. -/
#check (Real.tendstoUniformly_nat_mul_add_sin_div_nat : TendstoUniformly
      (fun n : ℕ => fun x : {x // x ∈ Set.Icc (0 : ℝ) 1} =>
        (((Nat.succ n : ℝ) * (x : ℝ) +
            Real.sin ((Nat.succ n : ℝ) * (x : ℝ) ^ (2 : ℕ))) /
          (Nat.succ n : ℝ)))
      (fun x : {x // x ∈ Set.Icc (0 : ℝ) 1} => (x : ℝ)) atTop)

/- Definition 6.1.12: A sequence of bounded functions `fₙ : S → ℝ` is
uniformly Cauchy (Cauchy in the uniform norm) if for every `ε > 0` there
exists `N` such that for all `m, k ≥ N`, the uniform norm of `fₘ - fₖ` on `S`
is less than `ε`. -/
#check (supNormCauchy_def : ∀ {S : Type u} (f : ℕ → S → ℝ),
  SupNormCauchy f ↔
    ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ m ≥ N, ∀ k ≥ N,
      supNormOn (Set.univ : Set S) (fun x => f m x - f k x) < ε)

/- Proposition 6.1.13: For bounded functions `fₙ : S → ℝ`, the sequence is
uniformly Cauchy (Cauchy in the uniform norm) if and only if there exists a
function `f : S → ℝ` such that `fₙ` converges uniformly to `f`. -/
#check (supNormCauchy_iff_exists_tendstoUniformly : ∀ {S : Type u} (f : ℕ → S → ℝ),
  (∀ n, BddAbove ((fun x => |f n x|) '' (Set.univ : Set S))) →
  (SupNormCauchy f ↔ ∃ g : S → ℝ, TendstoUniformly f g atTop))

end Section01
end Chap06
