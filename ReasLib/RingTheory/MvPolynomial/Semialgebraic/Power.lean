/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Normed.Lp.Gauge
public import ReasLib.RingTheory.MvPolynomial.Semialgebraic.Polynomial
public import ReasLib.RingTheory.MvPolynomial.Semialgebraic.Operations
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Semialgebraicity of power graphs and ℓᵖ gauges

On positive inputs and outputs, the graph of the rational power `a / b`
is given by the polynomial equation `t ^ b - s ^ a = 0`. Semialgebraicity
of this graph yields semialgebraicity of the ℓᵖ gauge for positive rational
`p` by summing powers of absolute coordinates and taking the reciprocal power.

For positive irrational `p` in positive dimension, the `p`-th power of the
gauge fails to be semialgebraic. Restriction to a coordinate axis gives the
graph of `s ↦ |s| ^ p`, whose positive branch cannot lie in the zero locus
of any nonzero polynomial because distinct monomials have distinct weighted
exponents there.
-/

public section

open scoped BigOperators Topology

/-- A nonnegative `b`-th root of `s ^ a` is the rational power of `s`. -/
private lemma natPow_eq_iff_rpow {a b : ℕ} (hb : 0 < b) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) : t ^ b = s ^ a ↔ t = s ^ ((a : ℝ) / b) := by
  -- Compute the `b`-th power of the proposed root, then use injectivity on `Ici 0`.
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hpow : (s ^ ((a : ℝ) / b)) ^ b = s ^ a := by
    rw [← Real.rpow_mul_natCast hs, div_mul_cancel₀ _ hb', Real.rpow_natCast]
  rw [← hpow, ← Real.rpow_natCast t, ← Real.rpow_natCast (s ^ ((a : ℝ) / b))]
  exact Real.rpow_left_inj ht (Real.rpow_nonneg hs _) hb'

/-- A point of the two-coordinate plane is positive exactly when
its input and output coordinates are positive. -/
private lemma mem_positivePlane_iff (point : Option Unit → ℝ) :
    point ∈ Set.pi Set.univ (fun _ ↦ Set.Ioi (0 : ℝ)) ↔
      0 < point none ∧ 0 < point (some ()) := by
  -- Check the output coordinate separately from the sole input coordinate.
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioi, Option.forall]
  exact and_congr_right (fun _ ↦ ⟨fun h ↦ h (), fun h ⟨⟩ ↦ h⟩)

/-- The graph of the positive rational power is the zero locus of
`t ^ b - s ^ a` in the positive orthant. -/
theorem Set.rationalPowerGraph_eq (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    {point : Option Unit → ℝ | 0 < point (some ()) ∧ 0 < point none ∧
      point none = Real.rpow (point (some ())) ((a : ℝ) / b)} =
    {point : Option Unit → ℝ | point none ^ b - point (some ()) ^ a = 0} ∩
      Set.pi Set.univ (fun _ : Option Unit ↦ Set.Ioi (0 : ℝ)) := by
  -- The orthant supplies exactly the two signs needed for root uniqueness.
  ext point
  simp only [mem_ofPred_eq, Set.mem_inter_iff, mem_positivePlane_iff, sub_eq_zero]
  constructor
  · rintro ⟨hs, ht, h⟩
    exact ⟨(natPow_eq_iff_rpow hb hs.le ht.le).mpr h, ht, hs⟩
  · rintro ⟨h, ht, hs⟩
    exact ⟨hs, ht, (natPow_eq_iff_rpow hb hs.le ht.le).mp h⟩

/-- The graph of a positive rational power on positive inputs is
semialgebraic. -/
theorem Set.isSemialgebraic_rationalPowerGraph (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    Set.isSemialgebraic {point : Option Unit → ℝ | 0 < point (some ()) ∧ 0 < point none ∧
      point none = Real.rpow (point (some ())) ((a : ℝ) / b)} := by
  -- Use one clause: the polynomial equality and the two strict orthant tests.
  rw [Set.rationalPowerGraph_eq a b ha hb]
  refine Set.isSemialgebraic_iff.mpr ⟨1, 2,
    fun _ _ ↦ .X none ^ b - .X (some ()) ^ a,
    fun _ ↦ ![-MvPolynomial.X none, -MvPolynomial.X (some ())], ?_⟩
  intro point
  simp only [Set.mem_inter_iff, mem_ofPred_eq, mem_positivePlane_iff,
    Fin.exists_fin_one, Fin.forall_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, map_sub, map_pow, map_neg,
    MvPolynomial.eval_X, neg_lt_zero]
  tauto

/-- The graph of a positive rational power of an absolute coordinate
is semialgebraic, including at a zero coordinate. -/
private lemma Function.isSemialgebraic_abs_rationalPower_coord {ι : Type*} [Finite ι] (i : ι)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Function.isSemialgebraic (fun x : ι → ℝ ↦ (Real.rpow |x i| ((a : ℝ) / b) : WithTop ℝ)) := by
  -- Use a clause per sign of the input, with the zero case recording both coordinates as zero.
  refine Function.isSemialgebraic_iff.mpr (Set.isSemialgebraic_iff.mpr ⟨3, 2,
    ![fun _ ↦ .X none ^ b - .X (some i) ^ a,
      fun _ ↦ .X none ^ b - (-.X (some i)) ^ a,
      ![.X none, .X (some i)]],
    ![![-.X none, -.X (some i)], ![-.X none, .X (some i)], ![-1, -1]], ?_⟩)
  intro point
  simp only [Function.mem_finiteGraph, Function.comp_apply, WithTop.coe_eq_coe, Real.rpow_eq_pow,
    Fin.exists_fin_succ, Fin.exists_fin_zero, or_false, Fin.forall_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Matrix.cons_val_one, map_sub, map_pow, map_neg,
    map_one, MvPolynomial.eval_X, sub_eq_zero, neg_lt_zero, zero_lt_one, and_true]
  have hr : 0 < ((a : ℝ) / b) := div_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb)
  constructor
  · intro h
    rcases lt_trichotomy (point (some i)) 0 with hs | hs | hs
    · have ht : 0 < point none := h ▸ Real.rpow_pos_of_pos (abs_pos.mpr hs.ne) _
      right
      left
      rw [abs_of_neg hs] at h
      have hpow := (natPow_eq_iff_rpow hb (neg_nonneg.mpr hs.le) ht.le).mpr h.symm
      tauto
    · right
      right
      have ht : point none = 0 := by
        simpa only [hs, abs_zero, Real.zero_rpow hr.ne'] using h.symm
      exact ⟨ht, hs⟩
    · have ht : 0 < point none := h ▸ Real.rpow_pos_of_pos (abs_pos.mpr hs.ne') _
      left
      rw [abs_of_pos hs] at h
      have hpow := (natPow_eq_iff_rpow hb hs.le ht.le).mpr h.symm
      tauto
  · rintro (⟨⟨h, ht⟩, _, hs⟩ | ⟨⟨h, ht⟩, _, hs⟩ | ⟨ht, hs⟩)
    · rw [abs_of_pos hs]
      exact ((natPow_eq_iff_rpow hb hs.le ht.le).mp h).symm
    · rw [abs_of_neg hs]
      exact ((natPow_eq_iff_rpow hb (neg_nonneg.mpr hs.le) ht.le).mp h).symm
    · rw [ht, hs, abs_zero, Real.zero_rpow hr.ne']

/-- The ℓᵖ gauge is semialgebraic on all coordinates for positive rational `p`. -/
theorem Function.isSemialgebraic_lpGauge {d : ℕ} (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    Function.isSemialgebraic (fun x : Fin d → ℝ ↦
      (‖WithLp.toLp (ENNReal.ofReal ((a : ℝ) / b)) x‖ : WithTop ℝ)) := by
  -- Sum the coordinate powers, then compose with the reciprocal rational power.
  let inner (x : Fin d → ℝ) (_ : Unit) := ∑ i, |x i| ^ ((a : ℝ) / b)
  have hInner (j : Unit) : Function.isSemialgebraic (fun x ↦ (inner x j : WithTop ℝ)) := by
    simpa only [inner, WithTop.coe_sum, Real.rpow_eq_pow] using
      Function.isSemialgebraic_finsetSum Finset.univ
      (fun i (x : Fin d → ℝ) ↦ (Real.rpow |x i| ((a : ℝ) / b) : WithTop ℝ))
      (fun i _ ↦ Function.isSemialgebraic_abs_rationalPower_coord i ha hb)
  have h := Function.isSemialgebraic_comp inner _ hInner
    (Function.isSemialgebraic_abs_rationalPower_coord () hb ha)
  have hp : 0 < ((a : ℝ) / b) := div_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb)
  have hrecip : 1 / ((a : ℝ) / b) = (b : ℝ) / a := by rw [one_div_div]
  have hNonneg (x : Fin d → ℝ) : 0 ≤ inner x () :=
    Finset.sum_nonneg (fun i _ ↦ Real.rpow_nonneg (abs_nonneg (x i)) _)
  convert h using 1
  funext x
  simp only [WithLp.norm_toLp_ofReal_eq_sum_abs_rpow _ hp, hrecip, Function.comp_apply, abs_of_nonneg (hNonneg x),
    Real.rpow_eq_pow, inner]

/-- For irrational `p`, distinct two-variable monomials have distinct
degrees after substituting `s` and `s ^ p`. -/
private lemma weightedDegreeInjective {p : ℝ} (hp : Irrational p) :
    Function.Injective (fun m : Option Unit →₀ ℕ ↦ (m (some ()) : ℝ) + p * m none) := by
  intro m n h
  -- Unequal degrees in the output variable would express `p` as an integer ratio.
  have hnone : m none = n none := by
    by_contra hne
    have hne' : (m none : ℝ) ≠ n none := Nat.cast_injective.ne hne
    have hmul : p * ((m none : ℝ) - n none) = (n (some ()) : ℝ) - m (some ()) := by
      dsimp only at h
      linarith only [h, mul_sub p (m none : ℝ) (n none : ℝ)]
    apply hp.ne_rational ((n (some ()) : ℤ) - m (some ())) ((m none : ℤ) - n none)
    push_cast
    exact (eq_div_iff (sub_ne_zero.mpr hne')).mpr hmul
  have hsome : m (some ()) = n (some ()) := by
    apply Nat.cast_injective (R := ℝ)
    simpa only [hnone, add_left_inj] using h
  ext j
  cases j with
  | none => exact hnone
  | some u =>
    cases u
    exact hsome

/-- On the positive power curve a polynomial evaluates as a
finite sum of powers with monomial degrees weighted by `1` and `p`. -/
private lemma evalPowerCurve (P : MvPolynomial (Option Unit) ℝ) (p : ℝ)
    {s : ℝ} (hs : 0 < s) :
    MvPolynomial.eval (Option.elim' (s ^ p) (fun _ ↦ s)) P =
      ∑ m ∈ P.support, P.coeff m * s ^ ((m (some ()) : ℝ) + p * m none) := by
  classical
  -- Expand in monomials, then combine the powers of the same positive base.
  conv_lhs => rw [P.as_sum, map_sum]
  refine Finset.sum_congr rfl (fun m _ ↦ ?_)
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Fintype.prod_option, Fintype.prod_unique, Real.rpow_add hs,
    Real.rpow_natCast, Real.rpow_mul_natCast hs.le]
  exact congrArg (P.coeff m * ·) (mul_comm _ _)

/-- A nonzero polynomial cannot vanish along the entire positive
graph of an irrational power. -/
private lemma notVanishingOnIrrationalPowerGraph {p : ℝ} (hp : Irrational p)
    {P : MvPolynomial (Option Unit) ℝ} (hP : P ≠ 0) :
    ∃ s : ℝ, 0 < s ∧ MvPolynomial.eval (Option.elim' (s ^ p) (fun _ ↦ s)) P ≠ 0 := by
  classical
  by_contra! hVanish
  let degree (m : Option Unit →₀ ℕ) := (m (some ()) : ℝ) + p * m none
  obtain ⟨m₀, hm₀, hmin⟩ := P.support.exists_min_image degree
    (MvPolynomial.support_nonempty.mpr hP)
  let normalized (s : ℝ) := ∑ m ∈ P.support, P.coeff m * s ^ (degree m - degree m₀)
  -- Dividing by the smallest power makes every exponent nonnegative.
  have hNormalized : normalized =ᶠ[𝓝[Set.Ioi 0] 0] fun _ ↦ 0 := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 0 < s := hs
    calc
      normalized s = (∑ m ∈ P.support, P.coeff m * s ^ degree m) * s ^ (-degree m₀) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun m _ ↦ ?_)
        rw [sub_eq_add_neg, Real.rpow_add hs', mul_assoc]
      _ = 0 := by rw [← evalPowerCurve P p hs', hVanish s hs', zero_mul]
  -- At zero only the unique monomial of least weighted degree survives.
  have hLim : Filter.Tendsto normalized (𝓝[Set.Ioi 0] 0) (𝓝 (normalized 0)) := by
    refine tendsto_finsetSum _ (fun m hm ↦ ?_)
    have he : 0 ≤ degree m - degree m₀ := sub_nonneg.mpr (hmin m hm)
    exact ((Real.continuousAt_rpow_const 0 _ (.inr he)).const_mul _).continuousWithinAt
  have hVal : normalized 0 = P.coeff m₀ := by
    unfold normalized
    rw [Finset.sum_eq_single m₀]
    · rw [sub_self, Real.rpow_zero, mul_one]
    · intro m hm hne
      have hlt : degree m₀ < degree m :=
        (hmin m hm).lt_of_ne (fun h ↦ hne ((weightedDegreeInjective hp h).symm))
      rw [Real.zero_rpow (sub_pos.mpr hlt).ne', mul_zero]
    · exact fun h ↦ (h hm₀).elim
  have hZero : Filter.Tendsto normalized (𝓝[Set.Ioi 0] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' hNormalized.symm
  exact MvPolynomial.mem_support_iff.mp hm₀ (hVal.symm.trans (tendsto_nhds_unique hLim hZero))

/-- The graph of a scalar function has empty interior in the
two-coordinate plane. -/
private lemma interiorPlaneGraph (f : ℝ → ℝ) :
    interior {x : Option Unit → ℝ | x none = f (x (some ()))} = ∅ := by
  -- Varying the output at fixed input would give an open subset of a singleton.
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  let line (t : ℝ) := Option.elim' t (fun _ : Unit ↦ x (some ()))
  have hLine : Continuous line := continuous_pi (fun i ↦
    match i with
    | none => continuous_id
    | some _ => continuous_const)
  have hAt : line (x none) = x := by
    funext i
    cases i with
    | none => rfl
    | some u =>
      cases u
      rfl
  have hSub : line ⁻¹' interior {x | x none = f (x (some ()))} ⊆ {f (x (some ()))} :=
    fun _ ht ↦
      (interior_subset (Set.mem_preimage.mp ht) :
        line _ ∈ {x : Option Unit → ℝ | x none = f (x (some ()))})
  have hMem : x none ∈ line ⁻¹' interior {x | x none = f (x (some ()))} := by
    simpa only [Set.mem_preimage, hAt] using hx
  have h := interior_maximal hSub (isOpen_interior.preimage hLine) hMem
  rw [interior_singleton] at h
  exact h

/-- Taking the gauge to its defining exponent on a coordinate
axis gives the same power of the absolute axis parameter. -/
private lemma lpNormPowSingle {d : ℕ} {p : ℝ} (hp : 0 < p) (i : Fin d) (s : ℝ) :
    Real.rpow ‖WithLp.toLp (ENNReal.ofReal p) (Pi.single (M := fun _ ↦ ℝ) i s)‖ p = |s| ^ p := by
  -- Only the axis coordinate contributes, and the two outer exponents cancel.
  have hsum : (∑ j, |Pi.single i s j| ^ p) = |s| ^ p := by
    rw [Fintype.sum_eq_single i, Pi.single_eq_same]
    intro j hj
    rw [Pi.single_eq_of_ne hj, abs_zero, Real.zero_rpow hp.ne']
  simp only [WithLp.norm_toLp_ofReal_eq_sum_abs_rpow _ hp, Real.rpow_eq_pow, hsum,
    ← Real.rpow_mul (Real.rpow_nonneg (abs_nonneg s) p), one_div_mul_cancel hp.ne', Real.rpow_one]

/-- For positive irrational `p` in positive dimension, the `p`-th
power of the ℓᵖ gauge is not semialgebraic. -/
theorem Function.not_isSemialgebraic_lpGauge_rpow {d : ℕ} (hd : 0 < d) (p : ℝ) (hp : 0 < p)
    (hIrrational : Irrational p) :
    ¬ Function.isSemialgebraic (fun x : Fin d → ℝ ↦
      (Real.rpow ‖WithLp.toLp (ENNReal.ofReal p) x‖ p : WithTop ℝ)) := by
  classical
  intro h
  let i : Fin d := ⟨0, hd⟩
  let P : Option (Fin d) → MvPolynomial (Option Unit) ℝ :=
    Option.elim' (.X none) (fun j ↦ if j = i then .X (some ()) else 0)
  -- Restrict to the coordinate axis using polynomial substitution in the graph.
  have hInput (x : Option Unit → ℝ) :
      (fun j ↦ MvPolynomial.eval x (P (some j))) = Pi.single i (x (some ())) := by
    funext j
    by_cases hj : j = i
    · simp only [hj, P, Option.elim'_some, ite_true, MvPolynomial.eval_X, Pi.single_eq_same]
    · simp only [P, Option.elim'_some, ite_eq_right hj, map_zero, Pi.single_eq_of_ne hj]
  have hPullback : (fun x ↦ fun j ↦ MvPolynomial.eval x (P j)) ⁻¹'
      Function.finiteGraph (fun x : Fin d → ℝ ↦
        (Real.rpow ‖WithLp.toLp (ENNReal.ofReal p) x‖ p : WithTop ℝ)) =
      {x : Option Unit → ℝ | x none = |x (some ())| ^ p} := by
    ext x
    simp only [Set.mem_preimage, Function.mem_finiteGraph, Function.comp_def, hInput,
      lpNormPowSingle hp, P, Option.elim'_none, MvPolynomial.eval_X, WithTop.coe_eq_coe,
      Set.mem_ofPred_eq, eq_comm]
  have hGraph := Set.isSemialgebraic_preimage_eval P (Function.isSemialgebraic_iff.mp h)
  rw [hPullback] at hGraph
  -- A nonzero polynomial must vanish on this empty-interior graph, including its positive branch.
  obtain ⟨Q, hQ, hVan⟩ := Set.isSemialgebraic_exists_polynomial_vanishing hGraph
    (interiorPlaneGraph (fun s ↦ |s| ^ p))
  obtain ⟨s, hs, hNonvan⟩ := notVanishingOnIrrationalPowerGraph hIrrational hQ
  have hsGraph : Option.elim' (s ^ p) (fun _ ↦ s) ∈
      {x : Option Unit → ℝ | x none = |x (some ())| ^ p} := by
    simp only [Set.mem_ofPred_eq, Option.elim'_none, Option.elim'_some, abs_of_pos hs]
  exact hNonvan (hVan _ hsGraph)
