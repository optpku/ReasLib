/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Data.PNat.Defs
public import ReasLib.Topology.Covering.Limit
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.ExtendFrom

/-!
# Continuous logarithms and normalized roots

Covering maps control logarithms and positive-integer roots. A continuous
logarithm on a simply connected, locally path-connected space is fixed by
one value. On a preconnected domain, branches in a single logarithm chart
differ by a constant. Continuous lifts by the exponential and power maps
converge at filters with preconnected bases, with the branched value zero
of the power map treated separately.
-/

public section

open scoped Topology

namespace Complex

open Filter

/-- If `exp f = c * g` on a preconnected set and `g` avoids the cut, the difference
between `f` and the principal logarithm of `g` is constant. The multiplier allows
the logarithm chart to be rotated or rescaled without choosing a logarithm of `c`. -/
theorem sub_log_eq_of_exp_eq_mul {X : Type*} [TopologicalSpace X] {S : Set X}
    {f g : X → ℂ} {c : ℂ} (hs : IsPreconnected S) (hf : ContinuousOn f S)
    (hg : ContinuousOn g S) (h : ∀ x ∈ S, exp (f x) = c * g x)
    (hslit : ∀ x ∈ S, g x ∈ slitPlane) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    f x - log (g x) = f y - log (g y) := by
  have he (x) (hx : x ∈ S) : exp (f x - log (g x)) = c := by
    have hx₀ := slitPlane_ne_zero (hslit x hx)
    rw [exp_sub, h x hx, exp_log hx₀, mul_div_cancel_right₀ _ hx₀]
  exact isCoveringMap_exp.constOn_of_comp hs (hf.fun_sub (hg.clog hslit))
    (fun x hx y hy => Subtype.ext ((he x hx).trans (he y hy).symm)) hx hy

/-- The branch comparison extends to any two points of the closure that are
still in the chart, even if some other boundary points meet the cut. -/
theorem sub_log_eq_of_mem_closure {X : Type*} [TopologicalSpace X] {S : Set X}
    {f g : X → ℂ} {c : ℂ} (hs : IsPreconnected S) (hf : Continuous f)
    (hg : Continuous g) (h : ∀ x, exp (f x) = c * g x)
    (hslit : ∀ x ∈ S, g x ∈ slitPlane) {x y : X} (hx : x ∈ closure S)
    (hy : y ∈ closure S) (hx' : g x ∈ slitPlane) (hy' : g y ∈ slitPlane) :
    f x - log (g x) = f y - log (g y) := by
  have ht : IsPreconnected (closure S ∩ g ⁻¹' slitPlane) :=
    hs.subset_closure (fun x hx => ⟨subset_closure hx, hslit x hx⟩) Set.inter_subset_left
  exact sub_log_eq_of_exp_eq_mul ht hf.continuousOn hg.continuousOn
    (fun x _ => h x) (fun _ h => h.2) ⟨hx, hx'⟩ ⟨hy, hy'⟩

/-- At a filter with a basis of preconnected sets, a continuous logarithm
converges whenever its exponential converges to a nonzero limit. -/
theorem tendsto_of_tendsto_exp_of_hasBasis {ι X : Type*} [TopologicalSpace X]
    {l : Filter X} {s : ι → Set X} {p : ι → Prop} {f : X → ℂ} {c : ℂ}
    (B : l.HasBasis p s) (hpc : ∀ i, p i → IsPreconnected (s i))
    (hf : ∀ i, p i → ContinuousOn f (s i)) (hc : c ≠ 0)
    (h : Tendsto (exp ∘ f) l (𝓝 c)) : ∃ z, exp z = c ∧ Tendsto f l (𝓝 z) :=
  (isCoveringMapOn_exp c hc).exists_tendsto_lift ⟨log c, exp_log hc⟩ B hpc hf h

/-- A continuous choice of a positive-integer root converges if the radicand
does and the filter admits a basis of preconnected sets. -/
theorem tendsto_of_tendsto_pow_of_hasBasis {ι X : Type*} [TopologicalSpace X]
    {l : Filter X} {s : ι → Set X} {p : ι → Prop} {f : X → ℂ} {c : ℂ} {n : ℕ}
    (B : l.HasBasis p s) (hpc : ∀ i, p i → IsPreconnected (s i))
    (hf : ∀ i, p i → ContinuousOn f (s i)) (hn : n ≠ 0)
    (h : Tendsto (fun x => f x ^ n) l (𝓝 c)) : ∃ z, z ^ n = c ∧ Tendsto f l (𝓝 z) := by
  by_cases hc : c = 0
  · subst c
    refine ⟨0, zero_pow hn, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
    filter_upwards [h (Metric.ball_mem_nhds _ (pow_pos hε n))] with x hx
    change f x ^ n ∈ Metric.ball (0 : ℂ) (ε ^ n) at hx
    rw [Metric.mem_ball, dist_zero_right, norm_pow] at hx
    rw [dist_zero_right]
    exact lt_of_not_ge fun hle => hx.not_ge (pow_le_pow_left₀ hε.le hle n)
  exact (isCoveringMapOn_npow n (by exact_mod_cast hn : (n : ℂ) ≠ 0) c hc).exists_tendsto_lift
    ⟨_, cpow_nat_inv_pow c hn⟩ B hpc hf h

/-- Extend a continuous choice of root over a convex set whenever the radicand
extends continuously to the closure. No restriction on its zero set is needed. -/
theorem exists_continuousOn_extension_of_pow_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set E} {f q : E → ℂ} {n : ℕ} (hn : n ≠ 0)
    (hs : Convex ℝ s) (hf : ContinuousOn f s) (hq : ContinuousOn q (closure s))
    (hpow : Set.EqOn (fun y => f y ^ n) q s) :
    ∃ g : E → ℂ, ContinuousOn g (closure s) ∧ Set.EqOn g f s ∧
      Set.EqOn (fun y => g y ^ n) q (closure s) := by
  have hlim (x : E) (hx : x ∈ closure s) :
      ∃ a, a ^ n = q x ∧ Tendsto f (𝓝[s] x) (𝓝 a) := by
    apply tendsto_of_tendsto_pow_of_hasBasis Metric.nhdsWithin_basis_ball
      (fun ε _ => ((convex_ball x ε).inter hs).isPreconnected)
      (fun _ _ => hf.mono Set.inter_subset_right) hn
    have hq' : Tendsto q (𝓝[s] x) (𝓝 (q x)) := (hq x hx).mono subset_closure
    exact hq'.congr' (eventually_of_mem self_mem_nhdsWithin fun _ hy => (hpow hy).symm)
  refine ⟨extendFrom s f, continuousOn_extendFrom Set.Subset.rfl ?_, extendFrom_extends hf, ?_⟩
  · intro x hx
    obtain ⟨a, _, ha⟩ := hlim x hx
    exact ⟨a, ha⟩
  · intro x hx
    obtain ⟨a, ha, ht⟩ := hlim x hx
    change extendFrom s f x ^ n = q x
    rw [extendFrom_eq hx ht]
    exact ha

/-- A continuous zero-free complex-valued function on a simply connected, locally
path-connected space has a unique continuous logarithm taking a prescribed value
at a basepoint, provided the exponential of that value agrees with the function
at the basepoint. -/
theorem existsUnique_continuous_log_lift {X : Type*} [TopologicalSpace X]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] {φ : X → ℂ}
    (hφc : Continuous φ) (hφne : ∀ x, φ x ≠ 0) (x₀ : X) (z₀ : ℂ)
    (h₀ : Complex.exp z₀ = φ x₀) :
    ∃! Ψ : C(X, ℂ), Ψ x₀ = z₀ ∧ ∀ x, Complex.exp (Ψ x) = φ x := by
  let f : C(X, {z : ℂ // z ≠ 0}) :=
    ⟨fun x ↦ ⟨φ x, hφne x⟩, hφc.subtype_mk _⟩
  have he : (⟨Complex.exp z₀, z₀.exp_ne_zero⟩ : {z : ℂ // z ≠ 0}) = f x₀ :=
    Subtype.ext h₀
  rcases Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts f x₀ z₀ he with
    ⟨Ψ, ⟨hΨ₀, hΨexp⟩, hΨuniq⟩
  refine ⟨Ψ, ⟨hΨ₀, ?_⟩, ?_⟩
  · intro x
    exact congrArg (fun z : {z : ℂ // z ≠ 0} ↦ z.val) (congr_fun hΨexp x)
  · rintro Ψ' ⟨hΨ'₀, hΨ'exp⟩
    apply hΨuniq
    refine ⟨hΨ'₀, ?_⟩
    funext x
    change (⟨Complex.exp (Ψ' x), (Ψ' x).exp_ne_zero⟩ : {z : ℂ // z ≠ 0}) = f x
    exact Subtype.ext (hΨ'exp x)

/-- On a preconnected space, if continuous complex functions `F` and `H` satisfy
`F ^ n = exp ∘ H` for a positive integer `n`, then `F x = exp (H x / n)` everywhere,
provided `F x₀ = 1` and `H x₀ = 0` at a basepoint. -/
theorem eq_exp_div_of_pow_eq_exp {X : Type*} [TopologicalSpace X]
    (hX : IsPreconnected (Set.univ : Set X)) {n : ℕ+} {F H : X → ℂ}
    (hF : Continuous F) (hH : Continuous H) (x₀ : X)
    (hF₀ : F x₀ = 1) (hH₀ : H x₀ = 0)
    (hpow : ∀ x, Complex.exp (H x) = F x ^ (n : ℕ)) :
    ∀ x, F x = Complex.exp (H x / (n : ℂ)) := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast n.ne_zero
  have hne (x) : F x ≠ 0 := by
    intro h
    exact exp_ne_zero (H x) (by rw [hpow, h, zero_pow n.ne_zero])
  let G (x : X) := exp (H x / (n : ℂ))
  have hG : Continuous G := continuous_exp.comp (hH.div_const _)
  have hGn (x) : G x ≠ 0 := exp_ne_zero _
  have hEq : Set.EqOn (fun x => (⟨F x, hne x⟩ : {z : ℂ // z ≠ 0}))
      (fun x => ⟨G x, hGn x⟩) Set.univ := by
    refine (isCoveringMap_npow (n : ℕ) hn).eqOn_of_comp_eqOn hX
      (hF.subtype_mk _).continuousOn (hG.subtype_mk _).continuousOn ?_ (Set.mem_univ x₀) ?_
    · intro x _
      apply Subtype.ext
      change F x ^ (n : ℕ) = exp (H x / (n : ℂ)) ^ (n : ℕ)
      rw [← exp_nat_mul, mul_div_cancel₀ _ hn, hpow]
    · exact Subtype.ext (by change F x₀ = G x₀; simp [G, hF₀, hH₀])
  exact fun x => congrArg Subtype.val (hEq (Set.mem_univ x))

end Complex
