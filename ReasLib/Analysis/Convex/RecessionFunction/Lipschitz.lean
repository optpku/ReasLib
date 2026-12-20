/-
Project repository: https://github.com/optpku/ReasLib
-/

module

/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Guangxuan Pan, Siyuan Shao, Zaiwen Wen
-/

public import ReasLib.Analysis.Convex.Lipschitz
public import ReasLib.Analysis.Convex.RecessionFunction.Real
public import ReasLib.Analysis.Convex.RecessionFunction
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Recession functions and Lipschitz continuity

A real-valued convex function on a Euclidean space is uniformly continuous
exactly when its recession function is finite everywhere. In this case the
function is globally Lipschitz. Directional lower limits of scaled ray
values give another criterion for finiteness. For an everywhere-finite
extended-real function, a global Lipschitz bound with coefficient `α` is
equivalent to the recession bound `f∞(y) ≤ α * ‖y‖` in every direction.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Sections 10 and 13.
-/

public section

open scoped Topology NNReal

/-- Uniform continuity of `f` on `univ` forces its recession function to be finite everywhere. -/
lemma Function.recessionFunctionFiniteEverywhere_of_uniformContinuousOn_univ {n : ℕ}
    {f : EuclideanSpace Real (Fin n) → Real}
    (hu : UniformContinuousOn f (Set.univ : Set (EuclideanSpace Real (Fin n)))) :
    Function.RecessionFunctionFiniteEverywhere f := by
  classical
  have hu' : UniformContinuous f := (uniformContinuousOn_univ : _ ↔ UniformContinuous f).1 hu
  rcases (Metric.uniformContinuous_iff.1 hu' 1 (by norm_num)) with ⟨δ, hδpos, hδ⟩
  intro y
  by_cases hy0 : y = 0
  · subst hy0
    refine ⟨0, by simp [Function.recessionFunction_zero]⟩
  · obtain ⟨N, hN⟩ : ∃ N : ℕ, ‖y‖ / δ < (N : ℝ) := exists_nat_gt (‖y‖ / δ)
    have hNpos : 0 < (N : ℝ) := by
      have hyδ : 0 ≤ ‖y‖ / δ := by
        exact div_nonneg (norm_nonneg y) (le_of_lt hδpos)
      exact lt_of_le_of_lt hyδ hN
    have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
    let u : EuclideanSpace Real (Fin n) := (1 / (N : ℝ)) • y
    have hu_norm : ‖u‖ < δ := by
      have hy_lt : ‖y‖ < δ * (N : ℝ) := by
        have : ‖y‖ < (N : ℝ) * δ := (div_lt_iff₀ hδpos).1 hN
        simpa [mul_comm, mul_left_comm, mul_assoc] using this
      have hy_div : ‖y‖ / (N : ℝ) < δ := by
        exact (div_lt_iff₀ hNpos).2 hy_lt
      have hposinv : 0 < (1 / (N : ℝ)) := one_div_pos.2 hNpos
      have : ‖u‖ = ‖y‖ / (N : ℝ) := by
        simp [u, norm_smul, div_eq_mul_inv, mul_comm]
      simpa [this] using hy_div
    have hdiff_bound : ∀ x : EuclideanSpace Real (Fin n), f (x + y) - f x ≤ (N : ℝ) := by
      intro x
      have hstep : ∀ k : ℕ,
          f (x + ((k + 1 : ℕ) : ℝ) • u) - f (x + (k : ℝ) • u) ≤ 1 := by
        intro k
        have hdist : dist (x + ((k + 1 : ℕ) : ℝ) • u) (x + (k : ℝ) • u) < δ := by
          have hdist0 : dist (((k + 1 : ℕ) : ℝ) • u) ((k : ℝ) • u) = ‖u‖ := by
            have hk :
                (((k + 1 : ℕ) : ℝ) - (k : ℝ)) = (1 : ℝ) := by
              simp [Nat.cast_add_one]
            have hsub :
                (((k + 1 : ℕ) : ℝ) • u) - ((k : ℝ) • u) = u := by
              calc
                (((k + 1 : ℕ) : ℝ) • u) - ((k : ℝ) • u)
                    = ((((k + 1 : ℕ) : ℝ) - (k : ℝ)) • u) := by
                        simpa [sub_smul] using (sub_smul ((k + 1 : ℕ) : ℝ) (k : ℝ) u).symm
                _ = (1 : ℝ) • u := by simp
                _ = u := by simp
            have hsub' : ((k : ℝ) + 1) • u - (k : ℝ) • u = u := by
              simpa [Nat.cast_add_one] using hsub
            simp [dist_eq_norm, Nat.cast_add_one, hsub']
          have hdist1 :
              dist (x + ((k + 1 : ℕ) : ℝ) • u) (x + (k : ℝ) • u) = ‖u‖ := by
            simpa [dist_add_left] using hdist0
          -- Avoid `simp` rewriting away the translation.
          rw [hdist1]
          exact hu_norm
        have hlt : dist (f (x + ((k + 1 : ℕ) : ℝ) • u)) (f (x + (k : ℝ) • u)) < 1 :=
          hδ hdist
        have hlt' : |f (x + ((k + 1 : ℕ) : ℝ) • u) - f (x + (k : ℝ) • u)| < 1 := by
          simpa [Real.dist_eq, abs_sub_comm, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
            hlt
        have : f (x + ((k + 1 : ℕ) : ℝ) • u) - f (x + (k : ℝ) • u) < 1 :=
          (abs_lt.1 hlt').2
        exact le_of_lt this
      have hbound' :
          ∀ m : ℕ, f (x + (m : ℝ) • u) - f x ≤ (m : ℝ) := by
        intro m
        induction m with
        | zero =>
            simp
        | succ m hm =>
            have hinc :
                f (x + ((m + 1 : ℕ) : ℝ) • u) - f (x + (m : ℝ) • u) ≤ 1 := hstep m
            have htel :
                f (x + ((m + 1 : ℕ) : ℝ) • u) - f x =
                  (f (x + ((m + 1 : ℕ) : ℝ) • u) - f (x + (m : ℝ) • u)) +
                    (f (x + (m : ℝ) • u) - f x) := by
              ring
            calc
              f (x + ((m + 1 : ℕ) : ℝ) • u) - f x
                  =
                    (f (x + ((m + 1 : ℕ) : ℝ) • u) - f (x + (m : ℝ) • u)) +
                      (f (x + (m : ℝ) • u) - f x) := htel
              _ ≤ 1 + (m : ℝ) := by
                    exact add_le_add hinc hm
              _ = ((m + 1 : ℕ) : ℝ) := by
                    simp [Nat.cast_add_one, add_comm]
      have hbound : f (x + (N : ℝ) • u) - f x ≤ (N : ℝ) := hbound' N
      have hNy : (N : ℝ) • u = y := by
        simp [u, hNne]
      simpa [hNy, add_assoc] using hbound
    have hsup : Function.recessionFunction f y ≤ ((N : ℝ) : EReal) := by
      rw [Function.recessionFunction_apply]
      refine sSup_le ?_
      intro r hr
      rcases hr with ⟨x, rfl⟩
      exact (EReal.coe_le_coe_iff.2 (hdiff_bound x))
    have hne_top : Function.recessionFunction f y ≠ (⊤ : EReal) := by
      intro htop
      have : (⊤ : EReal) ≤ ((N : ℝ) : EReal) := by simpa [htop] using hsup
      have : ((N : ℝ) : EReal) = (⊤ : EReal) := top_le_iff.mp this
      exact (EReal.coe_ne_top (N : ℝ)) this
    exact ⟨(Function.recessionFunction f y).toReal,
      (EReal.coe_toReal hne_top (Function.recessionFunction_ne_bot f y)).symm⟩

/-- A finite convex function on a Euclidean space is globally Lipschitz if its recession
function is finite everywhere. -/
lemma ConvexOn.lipschitzRelativeTo_of_recessionFunctionFiniteEverywhere {n : ℕ}
    {f : EuclideanSpace Real (Fin n) → Real}
    (hf : ConvexOn ℝ (Set.univ : Set (EuclideanSpace Real (Fin n))) f)
    (hfin : Function.RecessionFunctionFiniteEverywhere f) :
    Function.LipschitzRelativeTo f (Set.univ : Set (EuclideanSpace Real (Fin n))) := by
  let F : (Fin n → ℝ) → ℝ := fun x => f (WithLp.toLp (p := 2) x)
  let f0 : (Fin n → ℝ) → EReal := fun y => Function.recessionFunction f (WithLp.toLp (p := 2) y)
  have hFproper : ProperConvexFunctionOn Set.univ (fun x => (F x : EReal)) :=
    hf.properConvexFunctionOn_coe_comp_toLp
  -- The coordinate map is surjective and preserves addition, so both sets of increments agree.
  have hf0_plus (y : Fin n → ℝ) : f0 y = recessionIncrementSupOn Set.univ F y := by
    change Function.recessionFunction f (WithLp.toLp (p := 2) y) = _
    rw [Function.recessionFunction_apply, recessionIncrementSupOn]
    congr 1
    ext r
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨(x : Fin n → ℝ), Set.mem_univ _, by simp [F, WithLp.toLp_ofLp]⟩
    · rintro ⟨x, -, rfl⟩
      exact ⟨WithLp.toLp (p := 2) x, by simp [F]⟩
  have hprops := ERealFunction.recessionIncrementSupOn_properties hFproper rfl hf0_plus
  have hpos : PositivelyHomogeneous f0 := hprops.1
  have hf0proper : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f0 := hprops.2.1

  -- Finiteness of `f₀⁺` everywhere.
  have hf0_fin : ∀ y : Fin n → Real, ∃ r : Real, f0 y = (r : EReal) := by
    intro y
    simpa [f0] using hfin (WithLp.toLp (p := 2) y)
  have heff : effectiveDomain (Set.univ : Set (Fin n → Real)) f0 = Set.univ := by
    ext y
    constructor
    · intro hy; simp
    · intro hy
      rcases hf0_fin y with ⟨r, hr⟩
      have : f0 y ≠ (⊤ : EReal) := by simp [hr]
      simp [effectiveDomain_eq, lt_top_iff_ne_top, this]

  -- Lipschitz control of `f₀⁺` on the unit ball, hence a global linear bound by homogeneity.
  set S : Set (EuclideanSpace Real (Fin n)) := Metric.closedBall 0 1
  have hSclosed : IsClosed S := by
    simpa [S] using
      (Metric.isClosed_closedBall :
        IsClosed (Metric.closedBall (0 : EuclideanSpace Real (Fin n)) (1 : ℝ)))
  have hSbdd : Bornology.IsBounded S := by
    simpa [S] using
      (Metric.isBounded_closedBall :
        Bornology.IsBounded (Metric.closedBall (0 : EuclideanSpace Real (Fin n)) (1 : ℝ)))
  have hSsubset :
      S ⊆
        euclideanRelativeInterior n
          ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin n → Real)) f0) := by
    simp [S, heff, euclideanRelativeInterior_univ n]
  have hLipS :
      Function.LipschitzRelativeTo
        (fun x : EuclideanSpace Real (Fin n) => (f0 (x : Fin n → Real)).toReal) S :=
    ProperConvexFunctionOn.lipschitzRelativeTo_toReal_on_ri
      (n := n) (f := f0) (hf := hf0proper) (S := S) (hSclosed := hSclosed) (hSbdd := hSbdd)
      (hSsubset := hSsubset)
  rcases hLipS with ⟨K, hK⟩
  have h0S : (0 : EuclideanSpace Real (Fin n)) ∈ S := by simp [S]
  have hK_bound :
      ∀ u : EuclideanSpace Real (Fin n), u ∈ S →
        (f0 (u : Fin n → Real)).toReal ≤ (K : ℝ) := by
    intro u huS
    have hu_edist : edist u (0 : EuclideanSpace Real (Fin n)) ≤ (1 : ENNReal) := by
      have hu_dist : dist u (0 : EuclideanSpace Real (Fin n)) ≤ (1 : ℝ) := by
        simpa [S, Metric.mem_closedBall] using huS
      have :
          edist u (0 : EuclideanSpace Real (Fin n)) ≤ ENNReal.ofReal (1 : ℝ) :=
        (edist_le_ofReal (x := u) (y := (0 : EuclideanSpace Real (Fin n))) (r := (1 : ℝ))
              (by norm_num)).2 hu_dist
      simpa using this
    have hdistE :
        edist (f0 (u : Fin n → Real)).toReal (f0 (0 : Fin n → Real)).toReal ≤ (K : ENNReal) := by
      have hdistE' :=
        hK.edist_le_mul_of_le huS h0S hu_edist
      simpa [one_mul] using hdistE'
    have hdistR :
        dist (f0 (u : Fin n → Real)).toReal (f0 (0 : Fin n → Real)).toReal ≤ (K : ℝ) := by
      have ha :
          edist (f0 (u : Fin n → Real)).toReal (f0 (0 : Fin n → Real)).toReal ≠ (⊤ : ENNReal) := by
        exact edist_ne_top _ _
      have hb : (K : ENNReal) ≠ (⊤ : ENNReal) := by simp
      have htoReal :
          (edist (f0 (u : Fin n → Real)).toReal (f0 (0 : Fin n → Real)).toReal).toReal ≤
            ((K : ENNReal)).toReal :=
        (ENNReal.toReal_le_toReal ha hb).2 hdistE
      simpa [dist_edist] using htoReal
    have hdist' :
        |(f0 (u : Fin n → Real)).toReal - (f0 (0 : Fin n → Real)).toReal| ≤ (K : ℝ) := by
      simpa [Real.dist_eq] using hdistR
    have hzero : (f0 (0 : Fin n → Real)).toReal = 0 := by
      have : f0 (0 : Fin n → Real) = (0 : EReal) := by
        simpa [f0] using (Function.recessionFunction_zero (f := f))
      simp [this]
    have habs : |(f0 (u : Fin n → Real)).toReal| ≤ (K : ℝ) := by
      simpa [hzero, sub_eq_add_neg] using hdist'
    have : (f0 (u : Fin n → Real)).toReal ≤ |(f0 (u : Fin n → Real)).toReal| := le_abs_self _
    exact this.trans habs

  -- Global upper bound for the recession function.
  have hrec_le : ∀ v : EuclideanSpace Real (Fin n),
      Function.recessionFunction f v ≤ (((K : ℝ) * ‖v‖ : ℝ) : EReal) := by
    intro v
    by_cases hv0 : v = 0
    · subst hv0
      simp [Function.recessionFunction_zero]
    · have htpos : 0 < ‖v‖ := norm_pos_iff.2 hv0
      set u : EuclideanSpace Real (Fin n) := (‖v‖)⁻¹ • v
      have hu_norm : ‖u‖ = 1 := by
        simp [u, norm_smul, htpos.ne']
      have huS : u ∈ S := by
        -- `u` lies on the unit sphere, hence in the closed unit ball.
        simp [S, Metric.mem_closedBall, dist_eq_norm, hu_norm]
      have hfu_le : (f0 (u : Fin n → Real)).toReal ≤ (K : ℝ) := hK_bound u huS
      have hfu_ne_top : f0 (u : Fin n → Real) ≠ (⊤ : EReal) := by
        rcases hf0_fin (u : Fin n → Real) with ⟨r, hr⟩
        simp [hr]
      have hfu_ne_bot : f0 (u : Fin n → Real) ≠ (⊥ : EReal) :=
        hf0proper.2.2 (u : Fin n → Real) (by simp)
      have hfu_eq :
          f0 (u : Fin n → Real) = (((f0 (u : Fin n → Real)).toReal : ℝ) : EReal) := by
        exact (EReal.coe_toReal hfu_ne_top hfu_ne_bot).symm
      have hhom :
          f0 ((‖v‖ : ℝ) • (u : Fin n → Real)) = ((‖v‖ : ℝ) : EReal) * f0 (u : Fin n → Real) :=
        hpos (u : Fin n → Real) ‖v‖ htpos
      have hv_repr_fn : (‖v‖ : ℝ) • (u : Fin n → Real) = (v : Fin n → Real) := by
        ext i
        simp [u, htpos.ne']
      have hv_eq : f0 (v : Fin n → Real) = ((‖v‖ : ℝ) : EReal) * f0 (u : Fin n → Real) := by
        simpa [hv_repr_fn] using hhom
      have hmul_le :
          ((‖v‖ : ℝ) : EReal) * f0 (u : Fin n → Real) ≤
            ((‖v‖ : ℝ) : EReal) * ((K : ℝ) : EReal) := by
        have hvn : 0 ≤ ‖v‖ := norm_nonneg v
        have hreal :
            ‖v‖ * (f0 (u : Fin n → Real)).toReal ≤ ‖v‖ * (K : ℝ) :=
          mul_le_mul_of_nonneg_left hfu_le hvn
        have hcoe :
            ((‖v‖ * (f0 (u : Fin n → Real)).toReal : ℝ) : EReal) ≤
              ((‖v‖ * (K : ℝ) : ℝ) : EReal) :=
          (EReal.coe_le_coe_iff.2 hreal)
        calc
          ((‖v‖ : ℝ) : EReal) * f0 (u : Fin n → Real)
              = ((‖v‖ : ℝ) : EReal) *
                  (((f0 (u : Fin n → Real)).toReal : ℝ) : EReal) := by
                    simpa using
                      congrArg (fun t => ((‖v‖ : ℝ) : EReal) * t) hfu_eq
          _ = ((‖v‖ * (f0 (u : Fin n → Real)).toReal : ℝ) : EReal) := by
                    simp [EReal.coe_mul]
          _ ≤ ((‖v‖ * (K : ℝ) : ℝ) : EReal) := hcoe
          _ = ((‖v‖ : ℝ) : EReal) * ((K : ℝ) : EReal) := by
                    simp [EReal.coe_mul]
      have hv_toLp : WithLp.toLp (p := 2) (v : Fin n → Real) = v :=
        WithLp.toLp_ofLp 2 v
      have hrv : Function.recessionFunction f v = f0 (v : Fin n → Real) := by
        simp [f0, hv_toLp]
      -- Convert to the desired bound.
      have :
          Function.recessionFunction f v ≤ ((‖v‖ : ℝ) : EReal) * ((K : ℝ) : EReal) := by
        simpa [hrv, hv_eq] using hmul_le
      -- Commute scalars and rewrite as a real-coe.
      simpa [EReal.coe_mul, mul_assoc, mul_comm, mul_left_comm] using this

  -- Lipschitz estimate for `f` itself from the global recession bound.
  refine ⟨K, ?_⟩
  refine LipschitzOnWith.of_dist_le_mul (f := f) (fun x _ y _ => ?_)
  have hxyE :
      ((f y - f x : ℝ) : EReal) ≤ (((K : ℝ) * ‖y - x‖ : ℝ) : EReal) := by
    have h₁ :
        ((f (x + (y - x)) - f x : ℝ) : EReal) ≤ Function.recessionFunction f (y - x) :=
      Function.sub_le_recessionFunction (f := f) x (y - x)
    have h₂ :
        Function.recessionFunction f (y - x) ≤ (((K : ℝ) * ‖y - x‖ : ℝ) : EReal) :=
      hrec_le (y - x)
    simpa [add_sub_cancel] using le_trans h₁ h₂
  have hyxE :
      ((f x - f y : ℝ) : EReal) ≤ (((K : ℝ) * ‖y - x‖ : ℝ) : EReal) := by
    have h₁ :
        ((f (y + (x - y)) - f y : ℝ) : EReal) ≤ Function.recessionFunction f (x - y) :=
      Function.sub_le_recessionFunction (f := f) y (x - y)
    have h₂ :
        Function.recessionFunction f (x - y) ≤ (((K : ℝ) * ‖x - y‖ : ℝ) : EReal) :=
      hrec_le (x - y)
    have h₃ :
        (((K : ℝ) * ‖x - y‖ : ℝ) : EReal) = (((K : ℝ) * ‖y - x‖ : ℝ) : EReal) := by
      simp [norm_sub_rev]
    simpa [add_sub_cancel] using le_trans h₁ (h₂.trans_eq h₃)
  have hxy : f y - f x ≤ (K : ℝ) * ‖y - x‖ := by
    exact (EReal.coe_le_coe_iff.1 hxyE)
  have hyx : f x - f y ≤ (K : ℝ) * ‖y - x‖ := by
    exact (EReal.coe_le_coe_iff.1 hyxE)
  have hxy' : f y - f x ≤ (K : ℝ) * ‖x - y‖ := by
    simpa [norm_sub_rev] using hxy
  have hyx' : f x - f y ≤ (K : ℝ) * ‖x - y‖ := by
    simpa [norm_sub_rev] using hyx
  simp [dist_eq_norm_sub]
  exact (abs_sub_le_iff.2 ⟨hyx', hxy'⟩)

/-- A finite convex function on a Euclidean space is uniformly continuous precisely when
its recession function is finite everywhere. In that case it is globally Lipschitz. -/
theorem ConvexOn.uniformContinuousOn_univ_iff_recessionFinite {n : ℕ}
    {f : EuclideanSpace Real (Fin n) → Real}
    (hf : ConvexOn ℝ (Set.univ : Set (EuclideanSpace Real (Fin n))) f) :
    (UniformContinuousOn f (Set.univ : Set (EuclideanSpace Real (Fin n))) ↔
        Function.RecessionFunctionFiniteEverywhere f) ∧
      (Function.RecessionFunctionFiniteEverywhere f →
        Function.LipschitzRelativeTo f (Set.univ : Set (EuclideanSpace Real (Fin n)))) := by
  exact ⟨⟨Function.recessionFunctionFiniteEverywhere_of_uniformContinuousOn_univ,
    fun hfin => (hf.lipschitzRelativeTo_of_recessionFunctionFiniteEverywhere hfin).uniformContinuousOn⟩,
    hf.lipschitzRelativeTo_of_recessionFunctionFiniteEverywhere⟩

/-- A finite convex function has everywhere-finite recession if in every direction
the liminf of the ray values divided by the positive step is strictly below top. -/
lemma ConvexOn.recessionFunctionFiniteEverywhere_of_liminf_div_lt_top {n : ℕ}
    {f : EuclideanSpace Real (Fin n) → Real}
    (hf : ConvexOn ℝ (Set.univ : Set (EuclideanSpace Real (Fin n))) f)
    (hlim :
      ∀ y : EuclideanSpace Real (Fin n),
        Filter.liminf (fun t : ℝ => ((f (t • y) / t : Real) : EReal)) Filter.atTop < (⊤ : EReal)) :
    Function.RecessionFunctionFiniteEverywhere f := by
  classical
  intro y
  let g : ℝ → EReal := fun t => ((f (t • y) / t : Real) : EReal)
  let diff : ℝ → EReal := fun t => (((f (t • y) - f 0) / t : Real) : EReal)
  let c : EReal := ((|f 0| : Real) : EReal)
  have htend :
      Filter.Tendsto diff Filter.atTop (nhds (Function.recessionFunction f y)) := by
    simpa [diff] using (ConvexOn.tendsto_div_sub_to_recessionFunction (n := n) (f := f) hf y)
  have hdiff_le : ∀ᶠ t : ℝ in Filter.atTop, diff t ≤ g t + c := by
    have hge1 : ∀ᶠ t : ℝ in Filter.atTop, (1 : ℝ) ≤ t :=
      Filter.eventually_atTop.2 ⟨1, fun t ht => ht⟩
    filter_upwards [hge1] with t ht
    have htpos : 0 < t := lt_of_lt_of_le (by norm_num) ht
    have hreal : (f (t • y) - f 0) / t ≤ f (t • y) / t + |f 0| := by
      have hneg_le : (-f 0) / t ≤ |f 0| := by
        have h₁ : (-f 0) / t ≤ |f 0| / t := by
          exact div_le_div_of_nonneg_right (neg_le_abs (f 0)) (le_of_lt htpos)
        have h₂ : |f 0| / t ≤ |f 0| := div_le_self (abs_nonneg (f 0)) ht
        exact h₁.trans h₂
      -- `((a - b)/t) = a/t + (-b)/t` and bound the second term by `|b|`.
      have : f (t • y) / t + (-f 0) / t ≤ f (t • y) / t + |f 0| :=
        add_le_add_right hneg_le (f (t • y) / t)
      simpa [sub_eq_add_neg, add_div, add_assoc, add_left_comm, add_comm] using this
    have hE :
        diff t ≤ ((f (t • y) / t + |f 0| : Real) : EReal) :=
      (EReal.coe_le_coe_iff.2 hreal)
    simpa [g, diff, c, EReal.coe_add] using hE
  have hliminf_le :
      Filter.liminf diff Filter.atTop ≤ Filter.liminf (fun t : ℝ => g t + c) Filter.atTop :=
    Filter.liminf_le_liminf hdiff_le
  have hliminf_g_add :
      Filter.liminf (fun t : ℝ => g t + c) Filter.atTop < (⊤ : EReal) := by
    -- Since `c` is a finite constant, `liminf (c + g)` is bounded above by `c + liminf g`.
    let u : ℝ → EReal := fun _ => c
    have hu_ne_top : Filter.limsup u Filter.atTop ≠ (⊤ : EReal) := by
      simp [u, Filter.limsup_const, c]
    have hg_ne_top : Filter.liminf g Filter.atTop ≠ (⊤ : EReal) := by
      have : Filter.liminf g Filter.atTop < (⊤ : EReal) := by
        simpa [g] using hlim y
      exact this.ne
    have hle :
        Filter.liminf (fun t : ℝ => c + g t) Filter.atTop ≤
          c + Filter.liminf g Filter.atTop := by
      have hsum : Filter.liminf (u + g) Filter.atTop ≤
          Filter.limsup u Filter.atTop + Filter.liminf g Filter.atTop :=
        EReal.liminf_add_le (Or.inr hg_ne_top) (Or.inl hu_ne_top)
      have hsum_fun : u + g = (fun t => c + g t) := by
        funext t
        simp only [Pi.add_apply, u]
      simpa only [hsum_fun, u, Filter.limsup_const] using hsum
    have hlt : c + Filter.liminf g Filter.atTop < (⊤ : EReal) := by
      refine EReal.add_lt_top (EReal.coe_ne_top (|f 0|)) ?_
      have : Filter.liminf g Filter.atTop < (⊤ : EReal) := by
        simpa [g] using hlim y
      exact this.ne
    have : Filter.liminf (fun t : ℝ => c + g t) Filter.atTop < (⊤ : EReal) :=
      lt_of_le_of_lt hle hlt
    simpa [add_comm] using this
  have hliminf_diff_lt : Filter.liminf diff Filter.atTop < (⊤ : EReal) :=
    lt_of_le_of_lt hliminf_le hliminf_g_add
  have hne_top : Function.recessionFunction f y ≠ (⊤ : EReal) := by
    have hEq : Filter.liminf diff Filter.atTop = Function.recessionFunction f y :=
      (Filter.Tendsto.liminf_eq htend)
    have : Filter.liminf diff Filter.atTop ≠ (⊤ : EReal) := hliminf_diff_lt.ne
    simpa [hEq] using this
  have hne_bot : Function.recessionFunction f y ≠ (⊥ : EReal) :=
    Function.recessionFunction_ne_bot f y
  refine ⟨(Function.recessionFunction f y).toReal, ?_⟩
  exact (EReal.coe_toReal hne_top hne_bot).symm

/-- A finite convex function is globally Lipschitz if in every direction the liminf
of the ray values divided by the positive step is strictly below top. -/
theorem ConvexOn.lipschitzRelativeTo_univ_of_liminf_div_lt_top {n : ℕ}
    {f : EuclideanSpace Real (Fin n) → Real}
    (hf : ConvexOn ℝ (Set.univ : Set (EuclideanSpace Real (Fin n))) f)
    (hlim :
      ∀ y : EuclideanSpace Real (Fin n),
        Filter.liminf (fun t : ℝ => ((f (t • y) / t : Real) : EReal)) Filter.atTop <
          (⊤ : EReal)) :
    Function.LipschitzRelativeTo f (Set.univ : Set (EuclideanSpace Real (Fin n))) := by
  exact hf.lipschitzRelativeTo_of_recessionFunctionFiniteEverywhere
    (hf.recessionFunctionFiniteEverywhere_of_liminf_div_lt_top hlim)

/-- A globally Lipschitz real-valued function on a real normed space grows at most linearly
along each ray, so the extended-real liminf of its values divided by the step is below top. -/
theorem Function.LipschitzRelativeTo.liminf_div_smul_lt_top {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → ℝ}
    (hg : Function.LipschitzRelativeTo g Set.univ) :
    ∀ y : E, Filter.liminf (fun t : ℝ => ((g (t • y) / t : ℝ) : EReal)) Filter.atTop <
      (⊤ : EReal) := by
  intro y
  rcases hg with ⟨K, hK⟩
  let C : ℝ := |g 0| + (K : ℝ) * ‖y‖
  have h_event :
      ∀ᶠ t : ℝ in Filter.atTop, ((g (t • y) / t : ℝ) : EReal) ≤ (C : EReal) := by
    refine Filter.eventually_atTop.2 ⟨1, ?_⟩
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le (by norm_num) ht
    have habs : |g (t • y) - g 0| ≤ (K : ℝ) * ‖t • y‖ := by
      simpa only [Real.dist_eq, dist_zero_right] using
        hK.dist_le_mul (t • y) (Set.mem_univ _) 0 (Set.mem_univ _)
    have hupper : g (t • y) ≤ g 0 + (K : ℝ) * ‖t • y‖ := by
      have hsub := (abs_le.mp habs).2
      linarith
    have hterm : ((K : ℝ) * ‖t • y‖) / t = (K : ℝ) * ‖y‖ := by
      rw [norm_smul, Real.norm_of_nonneg htpos.le, mul_div_assoc,
        mul_div_cancel_left₀ ‖y‖ htpos.ne']
    have hdiv0 : g 0 / t ≤ |g 0| :=
      (div_le_div_of_nonneg_right (le_abs_self (g 0)) htpos.le).trans
        (div_le_self (abs_nonneg (g 0)) ht)
    apply EReal.coe_le_coe_iff.2
    calc
      g (t • y) / t ≤ (g 0 + (K : ℝ) * ‖t • y‖) / t :=
        div_le_div_of_nonneg_right hupper htpos.le
      _ = g 0 / t + (K : ℝ) * ‖y‖ := by rw [add_div, hterm]
      _ ≤ C := add_le_add hdiv0 le_rfl
  have hle :
      Filter.liminf (fun t : ℝ => ((g (t • y) / t : ℝ) : EReal)) Filter.atTop ≤
        (C : EReal) := by
    exact Filter.liminf_le_of_frequently_le' h_event.frequently
  exact hle.trans_lt (EReal.coe_lt_top C)

/-- If a real-valued function is bounded above pointwise by a globally Lipschitz function,
then the extended-real liminf of its values divided by the step along each ray is below top. -/
theorem Function.LipschitzRelativeTo.liminf_div_smul_lt_top_of_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ}
    (hglip : Function.LipschitzRelativeTo g Set.univ) (hfg : ∀ x, f x ≤ g x) :
    ∀ y : E, Filter.liminf (fun t : ℝ => ((f (t • y) / t : ℝ) : EReal)) Filter.atTop <
      (⊤ : EReal) := by
  intro y
  have h_event :
      ∀ᶠ t : ℝ in Filter.atTop,
        ((f (t • y) / t : ℝ) : EReal) ≤ ((g (t • y) / t : ℝ) : EReal) := by
    refine Filter.eventually_atTop.2 ⟨1, ?_⟩
    intro t ht
    have ht0 : 0 ≤ t := le_trans (by norm_num) ht
    exact EReal.coe_le_coe_iff.2 (div_le_div_of_nonneg_right (hfg (t • y)) ht0)
  exact (Filter.liminf_le_liminf h_event).trans_lt (hglip.liminf_div_smul_lt_top y)

/-- A finite convex function on Euclidean space is globally Lipschitz if it is bounded above
pointwise by a globally Lipschitz finite convex function. -/
theorem ConvexOn.lipschitzRelativeTo_univ_of_le_lipschitz {n : ℕ}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (_hgconv : ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin n))) g)
    (hglip : Function.LipschitzRelativeTo g (Set.univ : Set (EuclideanSpace ℝ (Fin n))))
    (hfconv : ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin n))) f)
    (hfg : ∀ x, f x ≤ g x) :
    Function.LipschitzRelativeTo f (Set.univ : Set (EuclideanSpace ℝ (Fin n))) :=
  hfconv.lipschitzRelativeTo_univ_of_liminf_div_lt_top (hglip.liminf_div_smul_lt_top_of_le hfg)

namespace ERealFunction

variable {E : Type*} [NormedAddCommGroup E]

/-- The real projections of the values of `f` satisfy a global Lipschitz bound
with real coefficient `α`. -/
@[expose] def HasLipschitzBound (f : E → EReal) (α : ℝ) : Prop :=
  ∀ z x, |(f z).toReal - (f x).toReal| ≤ α * ‖z - x‖

/-- At a nonnegative coefficient, a global bound on the real projections is the
metric Lipschitz condition for `EReal.toReal ∘ f`. -/
theorem hasLipschitzBound_iff_lipschitzWith (f : E → EReal) (α : ℝ≥0) :
    HasLipschitzBound f α ↔ LipschitzWith α (EReal.toReal ∘ f) := by
  simp only [HasLipschitzBound, lipschitzWith_iff_dist_le_mul, Function.comp_apply,
    dist_eq_norm, Real.norm_eq_abs]

/-- For an everywhere-finite function with global Lipschitz bound `α`, the
recession function at `y` is at most `α * ‖y‖`. -/
theorem recession_le_mul_norm_of_hasLipschitzBound {f : E → EReal} {α : ℝ}
    (hfinite : ∀ x, f x ≠ ⊤ ∧ f x ≠ ⊥) (hLip : HasLipschitzBound f α) :
    ∀ y, recessionFunctionEReal f y ≤ ((α * ‖y‖ : ℝ) : EReal) := by
  intro y
  refine (recessionFunctionEReal_le_iff f y _).2 fun x _ => ?_
  have hcoe (z : E) := EReal.coe_toReal (hfinite z).1 (hfinite z).2
  have hdiff : (f (x + y)).toReal - (f x).toReal ≤ α * ‖y‖ :=
    (le_abs_self _).trans (by simpa only [add_sub_cancel_left] using hLip (x + y) x)
  simpa only [EReal.coe_sub, hcoe] using EReal.coe_le_coe_iff.2 hdiff

/-- An everywhere-finite function has global Lipschitz bound `α` if its
recession function is dominated by `α * ‖y‖` in every direction `y`. -/
theorem hasLipschitzBound_of_recession_le_mul_norm {f : E → EReal} {α : ℝ}
    (hfinite : ∀ x, f x ≠ ⊤ ∧ f x ≠ ⊥)
    (hrec : ∀ y, recessionFunctionEReal f y ≤ ((α * ‖y‖ : ℝ) : EReal)) :
    HasLipschitzBound f α := by
  have hcoe (z : E) := EReal.coe_toReal (hfinite z).1 (hfinite z).2
  have hdiff (z x : E) : (f z).toReal - (f x).toReal ≤ α * ‖z - x‖ := by
    have hx : x ∈ effective_domain f :=
      mem_effective_domain.2 (lt_top_iff_ne_top.2 (hfinite x).1)
    have h := (recessionFunctionEReal_le_iff f (z - x) _).1 (hrec (z - x)) x hx
    apply EReal.coe_le_coe_iff.1
    rw [EReal.coe_sub, hcoe, hcoe]
    rwa [add_comm x (z - x), sub_add_cancel] at h
  intro z x
  have hforward := hdiff z x
  have hreverse := hdiff x z
  rw [norm_sub_rev x z] at hreverse
  exact abs_le.2 ⟨by linarith, hforward⟩

end ERealFunction
