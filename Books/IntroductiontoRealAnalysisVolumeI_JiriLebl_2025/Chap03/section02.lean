module
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.GroupWithZero
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Instances.Irrational
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Tactic
public import ReasLib.NumberTheory.Rational.Denominator
public import ReasLib.Analysis.SpecialFunctions.Jump
public import ReasLib.Analysis.SpecialFunctions.Dirichlet
public import ReasLib.Analysis.SpecialFunctions.Thomae
public import ReasLib.Topology.Indicator

@[expose] public section

open Filter
open Metric
open scoped Topology Rat

section Chap03
section Section02

/-- Definition 3.2.1. A function `f : S → ℝ` is continuous at a point `c ∈ S`
if for every `ε > 0` there exists `δ > 0` such that whenever `x ∈ S` satisfies
`|x - c| < δ`, then `|f x - f c| < ε`. A function is continuous on `S` if it is
continuous at every point of `S`. -/
def continuousAtInSet (S : Set ℝ) (f : S → ℝ) (c : S) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : S, |(x : ℝ) - (c : ℝ)| < δ → |f x - f c| < ε

/-- A function `f : S → ℝ` is continuous on `S` when it is continuous at every
point of `S`. -/
def continuousOnSet (S : Set ℝ) (f : S → ℝ) : Prop :=
  ∀ c : S, continuousAtInSet S f c

/-- The epsilon-delta continuity at a point agrees with mathlib's notion of
continuity for subtype domains. -/
theorem continuousAtInSet_iff (S : Set ℝ) (f : S → ℝ) (c : S) :
    continuousAtInSet S f c ↔ ContinuousAt f c := by
  constructor
  · intro h
    refine (continuousAt_iff).2 ?_
    intro ε hε
    obtain ⟨δ, hδ, hδprop⟩ := h ε hε
    refine ⟨δ, hδ, ?_⟩
    intro x hx
    have hx' : |(x : ℝ) - (c : ℝ)| < δ := by
      simpa [Real.dist_eq] using! hx
    have hfx : |f x - f c| < ε := hδprop x hx'
    simpa [Real.dist_eq] using hfx
  · intro h
    have h' := (continuousAt_iff).1 h
    intro ε hε
    obtain ⟨δ, hδ, hδprop⟩ := h' ε hε
    refine ⟨δ, hδ, ?_⟩
    intro x hx
    have hx' : dist x c < δ := by
      simpa [Real.dist_eq] using! hx
    have hfx : dist (f x) (f c) < ε := hδprop (x := x) hx'
    simpa [Real.dist_eq] using hfx

/-- Continuity on a set agrees with mathlib's `Continuous` for functions defined
on a subtype of `ℝ`. -/
theorem continuousOnSet_iff (S : Set ℝ) (f : S → ℝ) :
    continuousOnSet S f ↔ Continuous f := by
  constructor
  · intro h
    refine (continuous_iff_continuousAt).2 ?_
    intro c
    exact (continuousAtInSet_iff S f c).1 (h c)
  · intro h c
    have hc : ContinuousAt f c := (continuous_iff_continuousAt).1 h c
    exact (continuousAtInSet_iff S f c).2 hc

/-- Proposition 3.2.2. For a function `f : S → ℝ` on a set `S ⊆ ℝ` and a
point `c ∈ S`:
(i) if `c` is not a cluster point of `S`, then `f` is continuous at `c`;
(ii) the ordinary-neighborhood convergence clause below is definitionally
equivalent to continuity. The punctured-limit assertion in the text is
recorded by the following canonical check;
(iii) `f` is continuous at `c` if and only if for every sequence
`(x_n) ⊆ S` with `x_n → c`, one has `f (x_n) → f c`. -/
lemma proposition_3_2_2 (S : Set ℝ) (f : S → ℝ) (c : S) :
    (¬ (c : ℝ) ∈ closure (S \ ({(c : ℝ)} : Set ℝ)) →
      ContinuousAt f c) ∧
    ((c : ℝ) ∈ closure (S \ ({(c : ℝ)} : Set ℝ)) →
      (ContinuousAt f c ↔ Filter.Tendsto f (𝓝 c) (𝓝 (f c)))) ∧
    (ContinuousAt f c ↔
      ∀ u : ℕ → S,
        Filter.Tendsto (fun n => (u n : ℝ)) atTop (𝓝 (c : ℝ)) →
          Filter.Tendsto (fun n => f (u n)) atTop (𝓝 (f c))) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro hnot
    set U := (closure (S \ ({(c : ℝ)} : Set ℝ)))ᶜ
    have hUopen : IsOpen U := (isClosed_closure).isOpen_compl
    have hUc : (c : ℝ) ∈ U := by simpa [U] using hnot
    have hpre :
        {x : S | (x : ℝ) ∈ U} = ({c} : Set S) := by
      ext x
      constructor
      · intro hx
        have hxnot :
            (x : ℝ) ∉ closure (S \ ({(c : ℝ)} : Set ℝ)) := by
          simpa [U] using hx
        by_contra hx_ne
        have hx_ne' : (x : ℝ) ≠ (c : ℝ) := by
          intro h
          apply hx_ne
          ext
          simp [h]
        have hx_mem :
            (x : ℝ) ∈ S \ ({(c : ℝ)} : Set ℝ) := by
          refine ⟨x.property, ?_⟩
          simpa [Set.mem_singleton_iff] using hx_ne'
        have hx_closure :
            (x : ℝ) ∈ closure (S \ ({(c : ℝ)} : Set ℝ)) :=
          subset_closure hx_mem
        exact hxnot hx_closure
      · intro hx
        have hx' : x = c := by
          simpa [Set.mem_singleton_iff] using hx
        change (x : ℝ) ∈ U
        simpa [hx', U] using hUc
    have hx_mem :
        {x : S | (x : ℝ) ∈ U} ∈ 𝓝 c := by
      have hopen :
          IsOpen {x : S | (x : ℝ) ∈ U} :=
        hUopen.preimage continuous_subtype_val
      have hcin : c ∈ {x : S | (x : ℝ) ∈ U} := by
        change (c : ℝ) ∈ U
        simpa [U] using hUc
      exact hopen.mem_nhds hcin
    have hsingleton :
        ({c} : Set S) ∈ 𝓝 c := by
      simpa [hpre] using hx_mem
    refine (_root_.tendsto_nhds.2 ?_)
    intro s hs_open hfc
    have hsubset :
        ({c} : Set S) ⊆ f ⁻¹' s := by
      intro x hx
      have hx' : x = c := by
        simpa [Set.mem_singleton_iff] using hx
      simp [hx', hfc]
    exact Filter.mem_of_superset hsingleton hsubset
  · intro _; rfl
  · constructor
    · intro hf u hu
      have hdist_real :
          Tendsto (fun n => dist ((u n : ℝ)) (c : ℝ)) atTop (𝓝 (0 : ℝ)) := by
        simpa [tendsto_iff_dist_tendsto_zero] using hu
      have hdist_sub :
          Tendsto (fun n => dist (u n) c) atTop (𝓝 (0 : ℝ)) := by
        simpa using! hdist_real
      have hu_sub :
          Tendsto u atTop (𝓝 c) := by
        simpa [tendsto_iff_dist_tendsto_zero] using hdist_sub
      have hf_tend : Tendsto f (𝓝 c) (𝓝 (f c)) := hf
      exact hf_tend.comp hu_sub
    · intro hseq
      classical
      by_contra hcont
      have hnot :
          ¬ ∀ ε > 0,
              {x : S | dist (f x) (f c) < ε} ∈ 𝓝 c := by
        intro hprop
        exact hcont (Metric.tendsto_nhds.2 hprop)
      obtain ⟨ε, hε⟩ := not_forall.1 hnot
      have hε_pos_and :
          0 < ε ∧
            ({x : S | dist (f x) (f c) < ε} ∉ 𝓝 c) :=
        (_root_.not_imp.1 hε)
      rcases hε_pos_and with ⟨hε_pos, hε_fail⟩
      have hx_exists :
          ∀ δ > 0,
            ∃ x : S,
              dist (x : ℝ) (c : ℝ) < δ ∧
                ε ≤ dist (f x) (f c) := by
        intro δ hδ
        have hsubset :
            ¬ Metric.ball c δ ⊆ {x : S | dist (f x) (f c) < ε} := by
          intro hsub
          have hball : Metric.ball c δ ∈ 𝓝 c :=
            Metric.ball_mem_nhds c hδ
          have : {x : S | dist (f x) (f c) < ε} ∈ 𝓝 c :=
            Filter.mem_of_superset hball hsub
          exact hε_fail this
        obtain ⟨x, hx_ball, hx_not⟩ := Set.not_subset.1 hsubset
        have hx_dist :
            dist (x : ℝ) (c : ℝ) < δ := by
          simpa [Metric.mem_ball] using! hx_ball
        have hx_ge :
            ε ≤ dist (f x) (f c) := by
          have hnot_lt :
              ¬ dist (f x) (f c) < ε := by
            simpa using hx_not
          exact le_of_not_gt hnot_lt
        exact ⟨x, hx_dist, hx_ge⟩
      have hδ_pos :
          ∀ n : ℕ, 0 < (1 : ℝ) / (n.succ : ℝ) := fun n =>
        one_div_pos.2 (by
          simpa using (Nat.cast_pos.2 (Nat.succ_pos n)))
      choose u hu using fun n : ℕ =>
        hx_exists ((1 : ℝ) / (n.succ : ℝ)) (hδ_pos n)
      have hu_dist :
          ∀ n : ℕ, dist ((u n : ℝ)) (c : ℝ) <
              (1 : ℝ) / (n.succ : ℝ) := fun n =>
        (hu n).1
      have hu_lower :
          ∀ n : ℕ, ε ≤ dist (f (u n)) (f c) := fun n =>
        (hu n).2
      have hu_tendsto_real :
          Tendsto (fun n => (u n : ℝ)) atTop (𝓝 (c : ℝ)) := by
        have hnonneg :
            ∀ n, 0 ≤ dist ((u n : ℝ)) (c : ℝ) :=
          fun _ => dist_nonneg
        have hbound :
            ∀ n,
              dist ((u n : ℝ)) (c : ℝ) ≤
                (1 : ℝ) / (n.succ : ℝ) := fun n =>
          le_of_lt (hu_dist n)
        have hlim :
            Tendsto (fun n : ℕ => (1 : ℝ) / (n.succ : ℝ))
              atTop (𝓝 (0 : ℝ)) := by
          simpa [Nat.cast_succ, add_comm, add_left_comm, add_assoc] using
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        have hdist_lim :
            Tendsto (fun n => dist ((u n : ℝ)) (c : ℝ))
              atTop (𝓝 (0 : ℝ)) :=
          Filter.Tendsto.squeeze tendsto_const_nhds hlim hnonneg hbound
        simpa [tendsto_iff_dist_tendsto_zero] using hdist_lim
      have hnot_tend :
          ¬ Tendsto (fun n => f (u n)) atTop (𝓝 (f c)) := by
        intro hlim
        have h_event :=
          (Metric.tendsto_nhds.1 hlim) ε hε_pos
        rcases eventually_atTop.1 h_event with ⟨N, hN⟩
        have hless : dist (f (u N)) (f c) < ε := hN N le_rfl
        have hge : ε ≤ dist (f (u N)) (f c) := hu_lower N
        exact (not_lt_of_ge hge) hless
      have hlim := hseq u hu_tendsto_real
      exact hnot_tend hlim

section
variable {S : Set ℝ} (f : S → ℝ) (c : S)

/- Proposition 3.2.2. The punctured-limit criterion on the subtype domain:
convergence through points different from c is equivalent to continuity at c.
This is distinct from the ordinary-neighborhood compatibility clause above. -/
#check (continuousWithinAt_compl_self (f := f) (x := c) :
  Tendsto f (𝓝[≠] c) (𝓝 (f c)) ↔ ContinuousAt f c)
end

section
variable (x c : {x : ℝ // 0 < x})

/- Positive real subtype points are nonzero. -/
#check (ne_of_gt x.property : (x : ℝ) ≠ 0)

/- The reciprocal map is continuous at each positive subtype point. -/
#check (ContinuousAt.inv₀ continuous_subtype_val.continuousAt (ne_of_gt c.property) :
  ContinuousAt (fun x : {x : ℝ // 0 < x} => (x : ℝ)⁻¹) c)
end

/- Example 3.2.3. The reciprocal function on the positive real subtype is continuous. -/
#check (Continuous.inv₀ continuous_subtype_val (fun x => ne_of_gt x.property) :
  Continuous (fun x : {x : ℝ // 0 < x} => (x : ℝ)⁻¹))

section
variable (p : Polynomial ℝ)

/- Proposition 3.2.4. Evaluation of a real polynomial is continuous. -/
#check (Polynomial.continuous p : Continuous (fun x : ℝ => p.eval x))
end

/-- Proposition 3.2.5. If `f, g : S → ℝ` are continuous at `c ∈ S`, then:
(i) the sum `x ↦ f x + g x` is continuous at `c`;
(ii) the difference `x ↦ f x - g x` is continuous at `c`;
(iii) the product `x ↦ f x * g x` is continuous at `c`;
(iv) if additionally `g x ≠ 0` for all `x ∈ S`, the quotient
`x ↦ f x / g x` is continuous at `c`. -/
lemma proposition_3_2_5 {S : Set ℝ} {f g : S → ℝ} {c : S}
    (hf : ContinuousAt f c) (hg : ContinuousAt g c)
    (h0 : ∀ x : S, g x ≠ 0) :
    ContinuousAt (fun x : S => f x + g x) c ∧
      ContinuousAt (fun x : S => f x - g x) c ∧
      ContinuousAt (fun x : S => f x * g x) c ∧
      ContinuousAt (fun x : S => f x / g x) c := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using! hf.add hg
  · simpa [sub_eq_add_neg] using! hf.add hg.neg
  · simpa using! hf.mul hg
  · simpa using! hf.div hg (h0 c)

/- The real sine function is continuous. -/
#check (Real.continuous_sin : Continuous (fun x : ℝ => Real.sin x))

/- The real cosine function is continuous. -/
#check (Real.continuous_cos : Continuous (fun x : ℝ => Real.cos x))

/-- Example 3.2.6. The sine and cosine functions on `ℝ` are continuous. The
book justifies this using trigonometric identities and the estimates
`|sin x| ≤ |x|`, `|cos x| ≤ 1`, and `|sin x| ≤ 1`. -/
lemma example_3_2_6 :
    Continuous (fun x : ℝ => Real.sin x) ∧
      Continuous (fun x : ℝ => Real.cos x) := by
  exact ⟨Real.continuous_sin, Real.continuous_cos⟩

section
variable {A B : Set ℝ} {f : B → ℝ} {g : A → B} {c : A}
  (hg : ContinuousAt g c) (hf : ContinuousAt f (g c))

/- Proposition 3.2.7. The composition of functions continuous at the respective points is continuous. -/
#check (ContinuousAt.comp hf hg : ContinuousAt (fun x : A => f (g x)) c)
end

/- The reciprocal map x ↦ 1 / x = x⁻¹ is continuous on the positive real ray. -/
#check (ContinuousOn.inv₀ continuousOn_id (fun _ hx => ne_of_gt hx) :
  ContinuousOn (fun x : ℝ => x⁻¹) (Set.Ioi 0))

/- The same reciprocal map in the original quotient notation. -/
#check (ContinuousOn.div continuousOn_const continuousOn_id (fun _ hx => ne_of_gt hx) :
  ContinuousOn (fun x : ℝ => (1 : ℝ) / x) (Set.Ioi 0))

/- The sine of the reciprocal is continuous on the positive real ray. -/
#check (ContinuousOn.comp (g := Real.sin) (f := fun x : ℝ => 1 / x)
      (Real.continuous_sin.continuousOn : ContinuousOn Real.sin (Set.univ : Set ℝ))
    (ContinuousOn.div continuousOn_const continuousOn_id (fun _ hx => ne_of_gt hx) :
        ContinuousOn (fun x : ℝ => 1 / x) (Set.Ioi 0))
    (fun _ _ => Set.mem_univ _) :
  ContinuousOn (fun x : ℝ => Real.sin (1 / x)) (Set.Ioi 0))

/-- Example 3.2.8. The function `x ↦ (sin (1 / x))^2` is continuous on the
open interval `(0, ∞)`. -/
lemma example_3_2_8 :
    ContinuousOn (fun x : ℝ => (Real.sin (1 / x)) ^ 2) (Set.Ioi 0) := by
  have hsin :
      ContinuousOn (fun x : ℝ => Real.sin (1 / x)) (Set.Ioi 0) :=
    ContinuousOn.comp (g := Real.sin) (f := fun x : ℝ => 1 / x)
      (Real.continuous_sin.continuousOn : ContinuousOn Real.sin (Set.univ : Set ℝ))
      (ContinuousOn.div continuousOn_const continuousOn_id (fun _ hx => ne_of_gt hx) :
        ContinuousOn (fun x : ℝ => 1 / x) (Set.Ioi 0))
      (fun _ _ => Set.mem_univ _)
  simpa [pow_two] using! hsin.mul hsin

/-- Proposition 3.2.9. If there exists a sequence `(x_n)` in `S` converging to
`c` such that `(f (x_n))` does not converge to `f c`, then `f` is
discontinuous at `c`. -/
lemma proposition_3_2_9 {S : Set ℝ} {f : S → ℝ} {c : S}
    (h : ∃ u : ℕ → S,
      Filter.Tendsto (fun n => (u n : ℝ)) Filter.atTop (𝓝 (c : ℝ)) ∧
        ¬ Filter.Tendsto (fun n => f (u n)) Filter.atTop (𝓝 (f c))) :
    ¬ ContinuousAt f c := by
  intro hcont
  rcases h with ⟨u, hu, hnot⟩
  have hseq :=
    ((proposition_3_2_2 S f c).2.2).1 hcont
  exact hnot (hseq u hu)

section
variable (m : ℕ)

/- Even powers of −1 are 1. -/
#check (Even.neg_one_pow (even_two_mul m) : (-1 : ℝ) ^ (2 * m) = 1)

/- Odd powers of −1 are −1. -/
#check (Odd.neg_one_pow (show Odd (2 * m + 1) from ⟨m, rfl⟩) :
  (-1 : ℝ) ^ (2 * m + 1) = -1)
end

/- Example 3.2.10. The function `f : ℝ → ℝ` given by
`f x = -1` for `x < 0` and `f x = 1` for `x ≥ 0` has a jump discontinuity at
`0`. The left-limit along `x_n = -1 / n` is `-1`, the right-limit along
`x_n = 1 / n` is `1`, and along the alternating sequence
`x_n = (-1)^n / n` the values oscillate and diverge. -/
#check (Real.jumpDiscontinuity : ℝ → ℝ)

section
variable {x : ℝ} (hx : x < 0)

/- jumpDiscontinuity_of_neg. -/
#check (Real.jumpDiscontinuity_of_neg hx : Real.jumpDiscontinuity x = -1)
end

section
variable {x : ℝ} (hx : 0 ≤ x)

/- jumpDiscontinuity_of_nonneg. -/
#check (Real.jumpDiscontinuity_of_nonneg hx : Real.jumpDiscontinuity x = 1)
end

/- jumpDiscontinuity_left_sequence. -/
#check (Real.jumpDiscontinuity_left_sequence : Tendsto (fun n : ℕ => Real.jumpDiscontinuity (-((n.succ : ℝ)⁻¹)))
      atTop (𝓝 (-1 : ℝ)))

/- jumpDiscontinuity_right_sequence. -/
#check (Real.jumpDiscontinuity_right_sequence : Tendsto (fun n : ℕ => Real.jumpDiscontinuity ((n.succ : ℝ)⁻¹))
      atTop (𝓝 (1 : ℝ)))

/- jumpDiscontinuity_alternating_sequence_diverges. -/
#check (Real.jumpDiscontinuity_alternating_sequence_diverges : ¬ ∃ l : ℝ,
      Tendsto (fun n : ℕ =>
        Real.jumpDiscontinuity (((-1 : ℝ) ^ n) / (n.succ : ℝ))) atTop (𝓝 l))

/- Example 3.2.10. The jump function is discontinuous at zero. -/
#check (Real.not_continuousAt_jumpDiscontinuity_zero : ¬ ContinuousAt Real.jumpDiscontinuity 0)

/- Example 3.2.11. The Dirichlet function `f : ℝ → ℝ` defined by
`f x = 1` when `x` is rational and `f x = 0` when `x` is irrational is
discontinuous at every real number. -/
#check (Real.dirichlet : ℝ → ℝ)

section
variable {x : ℝ}
    (hx : ∃ q : ℚ, (q : ℝ) = x)

/- dirichlet_value_rational. -/
#check (Real.dirichlet_value_rational hx : Real.dirichlet x = 1)
end

section
variable {x : ℝ}
    (hx : ¬ ∃ q : ℚ, (q : ℝ) = x)

/- dirichlet_value_irrational. -/
#check (Real.dirichlet_value_irrational hx : Real.dirichlet x = 0)
end

section
variable (c : ℝ)

/- Example 3.2.11. The Dirichlet function is nowhere continuous. -/
#check (Real.not_continuousAt_dirichlet c : ¬ ContinuousAt Real.dirichlet c)
end

/- Example 3.2.12. The popcorn (Thomae) function on `(0, 1)` is defined by
`f (m / k) = 1 / k` when `m, k ∈ ℕ` are coprime and `m / k` is in lowest terms,
and `f x = 0` when `x` is irrational. It is continuous at every irrational
`c ∈ (0, 1)` and discontinuous at every rational `c ∈ (0, 1)`. -/
#check (Real.thomae : ℝ → ℝ)

section
variable (q : ℚ)

/- popcorn_value_rational. -/
#check (Real.thomae_value_rational q : Real.thomae (q : ℝ) = (q.den : ℝ)⁻¹)
end

section
variable {x : ℝ} (hx : Irrational x)

/- popcorn_value_irrational. -/
#check (Real.thomae_value_irrational hx : Real.thomae x = 0)
end

section
variable (K : ℕ)

/- finite_rat_interval_small_denom. -/
#check (Rat.finite_Icc_zero_one_den_le K : {q : ℚ | q ∈ Set.Icc (0 : ℚ) 1 ∧ q.den ≤ K}.Finite)
end

section
variable (K : ℕ)

/- finite_small_denom_rationals. -/
#check (Real.finite_Icc_zero_one_rat_den_le K : {x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧
      ∃ q : ℚ, (q : ℝ) = x ∧ q.den ≤ K}.Finite)
end

/-- Bounded-denominator rational real points in the closed unit interval form a finite set. -/
lemma finite_small_denom_rationals (K : ℕ) :
    {x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧
      ∃ q : ℚ, (q : ℝ) = x ∧ q.den ≤ K}.Finite :=
  Real.finite_Icc_zero_one_rat_den_le K

section
variable {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hc : ∃ q : ℚ, (q : ℝ) = c)

/- Example 3.2.12. The Thomae function is discontinuous at rational points of (0, 1). -/
#check (Real.not_continuousAt_thomae_of_rational hc0 hc1 hc : ¬ ContinuousAt Real.thomae c)
end

section
variable {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hc : Irrational c)

/- Example 3.2.12. The Thomae function is continuous at irrational points of (0, 1). -/
#check (Real.continuousAt_thomae_of_irrational hc0 hc1 hc : ContinuousAt Real.thomae c)
end

section
variable (c : ℝ)

/- There is a sequence of irrational points converging to every real center. -/
#check (mem_closure_iff_seq_limit (s := {x : ℝ | Irrational x}) (a := c) :
  c ∈ closure {x : ℝ | Irrational x} ↔
    ∃ u : ℕ → ℝ, (∀ n, Irrational (u n)) ∧ Tendsto u atTop (𝓝 c))
#check (dense_irrational c : c ∈ closure {x : ℝ | Irrational x})

/- There is a strictly increasing rational approximating sequence at every real center. -/
#check (Real.exists_seq_rat_strictMono_tendsto c :
  ∃ u : ℕ → ℚ, StrictMono u ∧ (∀ n, (u n : ℝ) < c) ∧
    Tendsto (fun n => (u n : ℝ)) atTop (𝓝 c))
end

/- Example 3.2.13. The function equal to 1 at zero and 0 elsewhere is the
singleton indicator. It is discontinuous at zero, continuous elsewhere, and
has punctured limit zero. Its restriction to the singleton is continuous. -/
#check (Set.indicator ({0} : Set ℝ) (fun _ => (1 : ℝ)) : ℝ → ℝ)

/- The defining equation of the singleton indicator is if x = 0 then 1 else 0. -/
example (x : ℝ) :
    ({0} : Set ℝ).indicator (fun _ => (1 : ℝ)) x = if x = 0 then 1 else 0 := by
  classical
  simp only [Set.indicator_apply, Set.mem_singleton_iff]

/- Example 3.2.13. The singleton indicator of height 1 is discontinuous at zero. -/
#check (Real.not_continuousAt_indicator_singleton 0 1 one_ne_zero :
  ¬ ContinuousAt (({0} : Set ℝ).indicator (fun _ => (1 : ℝ))) 0)

section
variable {x : ℝ} (hx : x ≠ 0)

/- The singleton indicator is continuous at every nonzero real point. -/
#check (ContinuousOn.continuousAt_indicator
    (continuousOn_const : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (interior {0}))
    (by
      intro h
      apply hx
      simpa using frontier_subset_closure h) :
  ContinuousAt (({0} : Set ℝ).indicator (fun _ => (1 : ℝ))) x)
end

/- The singleton indicator has punctured limit zero at zero. -/
#check (Real.tendsto_indicator_singleton_punctured 0 1 :
  Tendsto (({0} : Set ℝ).indicator (fun _ => (1 : ℝ))) (𝓝[≠] (0 : ℝ)) (𝓝 0))

/-- The restriction of the singleton indicator to its center is continuous. -/
lemma removableDiscontinuityExample_restrict_singleton :
    Continuous fun x : {x : ℝ // x = 0} =>
      ({0} : Set ℝ).indicator (fun _ => (1 : ℝ)) x := by
  classical
  have hconst :
      (fun x : {x : ℝ // x = 0} => ({0} : Set ℝ).indicator (fun _ => (1 : ℝ)) x) =
        fun _ : {x : ℝ // x = 0} => (1 : ℝ) := by
    funext x
    simp [x.property]
  simpa [hconst] using
    (continuous_const : Continuous fun _ : {x : ℝ // x = 0} => (1 : ℝ))

/- The singleton indicator is continuous on the complement of zero. -/
#check (Real.continuousOn_indicator_singleton_compl 0 1 :
  ContinuousOn (({0} : Set ℝ).indicator (fun _ => (1 : ℝ))) ({0}ᶜ : Set ℝ))

end Section02
end Chap03
