/-
Project repository: https://github.com/optpku/ReasLib
-/

module

/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yijie Wang, Yuhao Jiang, Zaiwen Wen
-/

public import ReasLib.Analysis.Convex.Conjugate.Sublevel
public import ReasLib.Analysis.Convex.HomogeneousHull.Convexity
public import ReasLib.Analysis.Convex.RecessionFunction
import Mathlib.Tactic.Linarith
import ReasLib.Topology.Semicontinuity.EReal

/-!
# Biconjugates of positively homogeneous hulls

For a proper lower semicontinuous convex function with positive finite value at
the origin, the biconjugate of its positively homogeneous hull under the
evaluation pairing is proper and convex. In finite dimension, if the function
also has negative infimum, the biconjugate's zero sublevel lies in the closed
conic hull of the original zero sublevel. Its recession directions lie in the
closure of the recession cone of the homogeneous hull.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 14.
-/

public section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The evaluation biconjugate of the positively homogeneous hull is proper and convex
for a proper convex lower semicontinuous function whose value at zero is finite and positive
on a locally convex real space. -/
theorem ERealFunction.properConvex_biconjugate_posHomHull
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {f : E → EReal} (hf : IsProperExtendedRealFunction f) (hfconv : ERealFunction.IsConvex f)
    (hf_closed : LowerSemicontinuous f) (hf0 : (0 : EReal) < f 0) (hf0_ltTop : f 0 < ⊤) :
    let p := LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ)
    let k := section14_posHomHull f
    let kcl := fenchelConjugateBilin p.flip (fenchelConjugateBilin p k)
    IsProperExtendedRealFunction kcl ∧ ERealFunction.IsConvex kcl := by
  classical
  intro p k kcl
  let kstar := fenchelConjugateBilin p k
  have hk_proper : IsProperExtendedRealFunction k :=
    (properConvex_posHomHull hf hfconv hf_closed hf0 hf0_ltTop).1

  -- A nonpositive value of the original conjugate gives a finite point for the hull conjugate.
  have hdom_kstar : effective_domain kstar =
      {φ : Module.Dual ℝ E | fenchelConjugateBilin p f φ ≤ 0} :=
    effectiveDomain_conjugate_posHomHull
  obtain ⟨ψ, hψ⟩ := conjugate_zeroSublevel_nonempty hf hfconv hf_closed hf0
  have hψdom : ψ ∈ effective_domain kstar := hdom_kstar.symm ▸ hψ
  have hkstar_proper : IsProperExtendedRealFunction kstar :=
    (isProperExtendedRealFunction_iff kstar).mpr
      ⟨fenchelConjugateBilin_ne_bot_of_proper p k hk_proper, ⟨ψ, hψdom⟩⟩

  have hk0 : k 0 = 0 := posHomHull_zero hf0 hf0_ltTop
  have hkcl_le_k : kcl ≤ k := fenchelConjugateBilin_biconjugate_le_of_proper p hk_proper
  have hkcl0 : kcl 0 < ⊤ := (hkcl_le_k 0).trans_lt (by rw [hk0]; exact EReal.coe_lt_top 0)
  refine ⟨(isProperExtendedRealFunction_iff kcl).mpr
    ⟨fenchelConjugateBilin_ne_bot_of_proper p.flip kstar hkstar_proper, ⟨0, hkcl0⟩⟩,
    (isConvex_iff_two_weights kcl).mpr ?_⟩
  intro x y a b ha hb hab
  have haE : (0 : EReal) ≤ (a : EReal) := by simpa [EReal.coe_nonneg] using ha
  have hbE : (0 : EReal) ≤ (b : EReal) := by simpa [EReal.coe_nonneg] using hb
  have habE : (a : EReal) + (b : EReal) = (1 : EReal) := by
    simpa [EReal.coe_add] using congrArg (fun r : ℝ => (r : EReal)) hab
  -- Rewrite `kcl` as an indexed supremum.
  have hkcl_repr :
      kcl = fun x : E => ⨆ φ : Module.Dual ℝ E, ((p x φ : EReal) - kstar φ) := by
    funext x
    classical
    simp [kcl, kstar, fenchelConjugateBilin, sSup_range]
  have hkcl_app (z : E) :
      kcl z = ⨆ φ : Module.Dual ℝ E, ((p z φ : EReal) - kstar φ) := by
    simpa using congrArg (fun g : E → EReal => g z) hkcl_repr
  -- Reduce to bounding each term in the `iSup`.
  rw [hkcl_app (a • x + b • y)]
  refine iSup_le ?_
  intro φ
  have hx_le : ((p x φ : EReal) - kstar φ) ≤ kcl x := by
    -- Evaluate one term in the supremum defining `kcl x`.
    have := le_iSup (fun ψ : Module.Dual ℝ E => (p x ψ : EReal) - kstar ψ) φ
    simpa [hkcl_app x] using this
  have hy_le : ((p y φ : EReal) - kstar φ) ≤ kcl y := by
    have := le_iSup (fun ψ : Module.Dual ℝ E => (p y ψ : EReal) - kstar ψ) φ
    simpa [hkcl_app y] using this
  have hterm :
      ((p (a • x + b • y) φ : EReal) - kstar φ) =
        (a : EReal) * ((p x φ : EReal) - kstar φ) + (b : EReal) * ((p y φ : EReal) - kstar φ) := by
    -- Use linearity of `φ` and distribute the scalars across the subtraction term-by-term.
    have hlin :
        (p (a • x + b • y) φ : EReal) =
          (a : EReal) * (p x φ : EReal) + (b : EReal) * (p y φ : EReal) := by
      -- `p z φ = φ z`.
      have hlinℝ : (p (a • x + b • y) φ : ℝ) = a * (p x φ : ℝ) + b * (p y φ : ℝ) := by
        simp [p, LinearMap.applyₗ, map_add, map_smul, smul_eq_mul]
      -- Cast to `EReal`.
      exact_mod_cast hlinℝ
    -- Prove the identity by rewriting the right-hand side.
    have ha_ne_top : (a : EReal) ≠ ⊤ := by simp
    have hb_ne_top : (b : EReal) ≠ ⊤ := by simp
    symm
    calc
      (a : EReal) * ((p x φ : EReal) - kstar φ) + (b : EReal) * ((p y φ : EReal) - kstar φ)
          =
          (a : EReal) * ((p x φ : EReal) + (-kstar φ)) +
            (b : EReal) * ((p y φ : EReal) + (-kstar φ)) := by
              simp [sub_eq_add_neg]
      _ =
          ((a : EReal) * (p x φ : EReal) + (a : EReal) * (-kstar φ)) +
            ((b : EReal) * (p y φ : EReal) + (b : EReal) * (-kstar φ)) := by
              rw [EReal.left_distrib_of_nonneg_of_ne_top haE ha_ne_top (p x φ : EReal) (-kstar φ)]
              rw [EReal.left_distrib_of_nonneg_of_ne_top hbE hb_ne_top (p y φ : EReal) (-kstar φ)]
      _ =
          ((a : EReal) * (p x φ : EReal) + (b : EReal) * (p y φ : EReal)) +
            ((a : EReal) * (-kstar φ) + (b : EReal) * (-kstar φ)) := by
              simp [add_assoc, add_left_comm, add_comm]
      _ =
          ((a : EReal) * (p x φ : EReal) + (b : EReal) * (p y φ : EReal)) +
            (((a : EReal) + (b : EReal)) * (-kstar φ)) := by
              congr 1
              simpa [add_comm, add_left_comm, add_assoc] using
                (EReal.right_distrib_of_nonneg (ha := haE) (hb := hbE) (c := -kstar φ)).symm
      _ =
          ((a : EReal) * (p x φ : EReal) + (b : EReal) * (p y φ : EReal)) + (-kstar φ) := by
              simp [habE]
      _ = ((a : EReal) * (p x φ : EReal) + (b : EReal) * (p y φ : EReal)) - kstar φ := by
              simp [sub_eq_add_neg]
      _ = (p (a • x + b • y) φ : EReal) - kstar φ := by
              rw [hlin]
  -- Apply monotonicity after rewriting the term.
  have hax :
      (a : EReal) * ((p x φ : EReal) - kstar φ) ≤ (a : EReal) * kcl x :=
    mul_le_mul_of_nonneg_left hx_le haE
  have hby :
      (b : EReal) * ((p y φ : EReal) - kstar φ) ≤ (b : EReal) * kcl y :=
    mul_le_mul_of_nonneg_left hy_le hbE
  -- Combine.
  -- (Use `hterm` to rewrite the left-hand side.)
  have haux :
      (a : EReal) * ((p x φ : EReal) - kstar φ) + (b : EReal) * ((p y φ : EReal) - kstar φ) ≤
        (a : EReal) * kcl x + (b : EReal) * kcl y :=
    add_le_add hax hby
  exact
    (calc
      ((p (a • x + b • y) φ : EReal) - kstar φ)
          =
          (a : EReal) * ((p x φ : EReal) - kstar φ) + (b : EReal) * ((p y φ : EReal) - kstar φ) := hterm
      _ ≤ (a : EReal) * kcl x + (b : EReal) * kcl y := haux)

open Filter
open scoped Pointwise Topology

namespace ERealFunction

/-- If a proper lower semicontinuous convex function has positive finite value at zero,
its positively homogeneous hull has an evaluation biconjugate that is nonpositive and
in the effective domain at zero. -/
theorem biconjugate_posHomHull_zero_mem_domain_and_le_zero
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    [FiniteDimensional ℝ E] [LocallyConvexSpace ℝ E]
    {f : E → EReal}
    (hf : IsProperExtendedRealFunction f) (hfconv : ERealFunction.IsConvex f) (hf_closed : LowerSemicontinuous f)
    (hf0 : (0 : EReal) < f 0) (hf0_ltTop : f 0 < ⊤) :
    let p := LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ)
    let k : E → EReal := section14_posHomHull (E := E) f
    let kcl : E → EReal := fenchelConjugateBilin p.flip (fenchelConjugateBilin p k)
    (0 : E) ∈ effective_domain kcl ∧ kcl 0 ≤ (0 : EReal) := by
  intro p k kcl
  have hk0 : k 0 = 0 :=
    ERealFunction.posHomHull_zero hf0 hf0_ltTop
  have hk_canonical := properConvex_posHomHull hf hfconv hf_closed hf0 hf0_ltTop
  have hkcl_le_k : ∀ x : E, kcl x ≤ k x :=
    fenchelConjugateBilin_biconjugate_le_of_proper p hk_canonical.1
  have hkcl0_le : kcl 0 ≤ (0 : EReal) := by
    simpa [hk0] using (hkcl_le_k 0)
  have hkcl0_dom : (0 : E) ∈ effective_domain kcl := by
    have : kcl 0 < ⊤ := lt_of_le_of_lt hkcl0_le (by simp)
    exact this
  exact ⟨hkcl0_dom, hkcl0_le⟩

/-- For the positively homogeneous hull of a proper lower semicontinuous convex function
with positive finite value at zero, any point where the evaluation biconjugate is
nonpositive lies in the closure of every strict sublevel at a positive threshold. -/
theorem mem_closure_posHomHull_strictSublevel_of_biconjugate_le_zero
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    [FiniteDimensional ℝ E] [LocallyConvexSpace ℝ E]
    {f : E → EReal}
    (hf : IsProperExtendedRealFunction f) (hfconv : ERealFunction.IsConvex f) (hf_closed : LowerSemicontinuous f)
    (hf0 : (0 : EReal) < f 0) (hf0_ltTop : f 0 < ⊤) :
    let p := LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ)
    let k : E → EReal := section14_posHomHull (E := E) f
    let kcl : E → EReal := fenchelConjugateBilin p.flip (fenchelConjugateBilin p k)
    ∀ {y : E}, kcl y ≤ (0 : EReal) →
      ∀ {ε : ℝ}, 0 < ε → y ∈ closure {z : E | k z < (ε : EReal)} := by
  intro p k kcl y hy ε hε
  classical
  -- Notation for the strict sublevel set and the real epigraph of `k`.
  let A : Set E := {z : E | k z < (ε : EReal)}
  let epi : Set (E × ℝ) := realEpigraph k
  let r0 : ℝ := ε / 2

  by_contra hycl
  have hr0_lt_ε : r0 < ε := by
    dsimp [r0]
    linarith
  have hnot_epi : (y, r0) ∉ closure epi :=
    not_mem_closure_realEpigraph_of_not_mem_closure_strictSublevel hr0_lt_ε
      (show y ∉ closure A from hycl)

  have hk0 : k 0 = 0 :=
    ERealFunction.posHomHull_zero hf0 hf0_ltTop
  have hk_canonical := properConvex_posHomHull hf hfconv hf_closed hf0 hf0_ltTop
  have hminor_k : ∃ (ψ₁ : Module.Dual ℝ E) (c₁ : ℝ), ∀ x, (ψ₁ x : EReal) + (c₁ : EReal) ≤ k x := by
    rcases
        (conjugate_zeroSublevel_nonempty hf hfconv hf_closed hf0) with
      ⟨ψ₁, hψ₁⟩
    have hψ₁_le_f : ∀ x : E, (ψ₁ x : EReal) ≤ f x :=
      (fenchelConjugateBilin_le_zero_iff p f ψ₁).1 hψ₁
    have hψ₁_le_k : ∀ x : E, (ψ₁ x : EReal) ≤ k x :=
      (linear_le_posHomHull_iff f ψ₁).mpr hψ₁_le_f
    refine ⟨ψ₁, 0, ?_⟩
    intro x
    simpa using (hψ₁_le_k x)
  obtain ⟨ψ, c, hr0_lt, hψ_le⟩ :=
    exists_affine_minorant_of_not_mem_closure_realEpigraph hk_canonical.1 hk_canonical.2 hk0
      hminor_k hnot_epi
  -- Turn `ψ + c ≤ k` into a bound on the Fenchel conjugate `k* ψ`.
  have hk_ne_bot : ∀ x : E, k x ≠ ⊥ := by
    exact hk_canonical.1.ne_bot
  have hconj_le : fenchelConjugateBilin p k ψ ≤ (-(c : EReal)) := by
    simpa using
      (fenchelConjugateBilin_le_neg_of_affine_minorant p (k := k) (ψ := ψ)
        (c := c) hk_ne_bot hψ_le)
  -- The certificate forces a positive lower bound on the biconjugate `kcl y`.
  have hr0_lt_kcl : (r0 : EReal) < kcl y := by
    simpa [kcl] using
      (lt_biconjugateBilin_of_affine_certificate p (k := k) (y := y) (ψ := ψ)
        (c := c) (r0 := r0) hr0_lt hconj_le)
  have hr0_pos : (0 : EReal) < (r0 : EReal) := by
    have : 0 < r0 := by
      dsimp [r0]
      linarith
    simpa using (EReal.coe_lt_coe_iff.2 this)
  have : (r0 : EReal) < (0 : EReal) := lt_of_lt_of_le hr0_lt_kcl hy
  exact (not_lt_of_gt hr0_pos) this

/-- If the hull value at `z` is below `ε` and `t * f x0` is below `-ε` for positive `t`,
then the hull value at `z + t • x0` is negative. -/
private theorem posHomHull_add_smul_lt_zero
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    [FiniteDimensional ℝ E] [LocallyConvexSpace ℝ E]
    {f : E → EReal}
    (hf : IsProperExtendedRealFunction f) (hfconv : ERealFunction.IsConvex f) (hf_closed : LowerSemicontinuous f)
    (hf0 : (0 : EReal) < f 0) (hf0_ltTop : f 0 < ⊤)
    {x0 z : E} {ε t : ℝ} (ht : 0 < t)
    (hz : section14_posHomHull (E := E) f z < (ε : EReal))
    (hx0 : (t : EReal) * f x0 < -(ε : EReal)) :
    section14_posHomHull (E := E) f (z + t • x0) < (0 : EReal) := by
  classical
  let k : E → EReal := section14_posHomHull (E := E) f
  have hk_subadd : ∀ x y : E, k (x + y) ≤ k x + k y :=
    ERealFunction.posHomHull_subadd hfconv
      (ERealFunction.posHomHull_ne_bot
        hf
        hfconv hf_closed hf0)
  have hk_smul_le : k (t • x0) ≤ (t : EReal) * f x0 :=
    section14_posHomHull_smul_le (E := E) (f := f) (t := t) ht x0
  have hk_smul_lt : k (t • x0) < -(ε : EReal) := lt_of_le_of_lt hk_smul_le hx0
  have hsum_lt : k z + k (t • x0) < (ε : EReal) + (-(ε : EReal)) :=
    EReal.add_lt_add (by simpa [k] using hz) (by simpa [k] using hk_smul_lt)
  have hsum_lt0 : k z + k (t • x0) < (0 : EReal) := by
    have hcancel : (ε : EReal) + (-(ε : EReal)) = (0 : EReal) := by
      -- `ε` is a real number, so cancellation reduces to `ε + (-ε) = 0` in `ℝ`.
      have hneg : (-(ε : EReal)) = ((-ε : ℝ) : EReal) := by simp
      calc
        (ε : EReal) + (-(ε : EReal)) = (ε : EReal) + ((-ε : ℝ) : EReal) := by rw [hneg]
        _ = ((ε + (-ε) : ℝ) : EReal) := by simpa using (EReal.coe_add ε (-ε)).symm
        _ = (0 : EReal) := by simp
    simpa [hcancel] using hsum_lt
  have hle : k (z + t • x0) ≤ k z + k (t • x0) := by
    simpa [k] using hk_subadd z (t • x0)
  exact lt_of_le_of_lt hle hsum_lt0

/-- If a proper lower semicontinuous convex function has positive finite value at zero and
negative infimum, the zero sublevel of the evaluation biconjugate of its positively
homogeneous hull lies in the closure of the hull’s strict zero sublevel. -/
theorem biconjugate_posHomHull_zeroSublevel_subset_closure_strictSublevel
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    [FiniteDimensional ℝ E] [LocallyConvexSpace ℝ E]
    {f : E → EReal}
    (hf : IsProperExtendedRealFunction f) (hfconv : ERealFunction.IsConvex f) (hf_closed : LowerSemicontinuous f)
    (hf0 : (0 : EReal) < f 0) (hf0_ltTop : f 0 < ⊤) (hInf : sInf (Set.range f) < (0 : EReal)) :
    let p := LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ)
    let k : E → EReal := section14_posHomHull (E := E) f
    let kcl : E → EReal := fenchelConjugateBilin p.flip (fenchelConjugateBilin p k)
    {y : E | kcl y ≤ (0 : EReal)} ⊆ closure {z : E | k z < (0 : EReal)} := by
  intro p k kcl
  classical
  intro y hy
  -- Choose a direction with `f x0 < 0`.
  have hInf' : (⨅ x, f x) < (0 : EReal) := by simpa only [sInf_range] using hInf
  obtain ⟨x0, hx0⟩ := iInf_lt_iff.mp hInf'
  have hx0k : k x0 < (0 : EReal) :=
    lt_of_le_of_lt (section14_posHomHull_le (E := E) (f := f) x0) hx0
  -- Extract a real `a` with `f x0 = a` to do the perturbation arithmetic in `ℝ`.
  have hfx0_ltTop : f x0 < ⊤ := lt_trans hx0 (by simp)
  let a := (f x0).toReal
  have ha : f x0 = (a : EReal) := (EReal.coe_toReal hfx0_ltTop.ne (hf.ne_bot x0)).symm
  have ha_lt0 : a < 0 := by
    have : (a : EReal) < (0 : EReal) := by simpa [ha] using hx0
    simpa using (EReal.coe_lt_coe_iff.1 this)

  -- Neighborhood formulation of closure.
  refine (mem_closure_iff_nhds).2 ?_
  intro U hU
  -- Split a neighborhood of `y` into `V + W ⊆ U`.
  have hpre :
      (fun p : E × E => p.1 + p.2) ⁻¹' U ∈ 𝓝 (y, (0 : E)) := by
    have hcont : ContinuousAt (fun p : E × E => p.1 + p.2) (y, (0 : E)) :=
      (continuous_add.continuousAt : _)
    simpa using hcont.preimage_mem_nhds (by simpa [add_zero] using hU)
  rcases (mem_nhds_prod_iff).1 hpre with ⟨V, hV, W, hW, hVW⟩
  have hVaddW : V + W ⊆ U := by
    intro x hx
    rcases hx with ⟨v, hv, w, hw, rfl⟩
    have : (v, w) ∈ (fun p : E × E => p.1 + p.2) ⁻¹' U := hVW ⟨hv, hw⟩
    simpa using this

  -- Pick a small `t > 0` with `t • x0 ∈ W`.
  have hcont_smul : Continuous fun t : ℝ => t • x0 := by
    exact continuous_id.smul continuous_const
  have hWx0 : {t : ℝ | t • x0 ∈ W} ∈ 𝓝 (0 : ℝ) := by
    have hW' : W ∈ 𝓝 ((0 : ℝ) • x0) := by simpa using hW
    exact hcont_smul.continuousAt.preimage_mem_nhds hW'
  rcases Metric.mem_nhds_iff.1 hWx0 with ⟨δ, hδpos, hδ⟩
  set t : ℝ := δ / 2
  have htpos : 0 < t := by
    dsimp [t]
    linarith
  have htW : t • x0 ∈ W := by
    have htball : t ∈ Metric.ball (0 : ℝ) δ := by
      have : t < δ := by
        dsimp [t]
        linarith
      have : |t| < δ := by simpa [abs_of_pos htpos] using this
      simpa [Metric.ball, Real.dist_eq, abs_sub_comm, sub_zero] using this
    exact (hδ htball)

  -- Choose a strict sublevel threshold `ε = -(t*a)/2 > 0`.
  set ε : ℝ := -(t * a) / 2
  have hεpos : 0 < ε := by
    have hta_neg : t * a < 0 := by nlinarith [htpos, ha_lt0]
    dsimp [ε]
    nlinarith
  have hx0_mul_lt : (t : EReal) * f x0 < -(ε : EReal) := by
    -- This is `t*a < t*a/2` in `ℝ` (since `t*a < 0`).
    have hlt : t * a < t * a / 2 := by
      have hta_neg : t * a < 0 := by nlinarith [htpos, ha_lt0]
      nlinarith
    have : ((t * a : ℝ) : EReal) < ((t * a / 2 : ℝ) : EReal) := by
      simpa using (EReal.coe_lt_coe_iff.2 hlt)
    -- Rewrite the endpoints using `ha` and the definition of `ε`.
    have hleft : (t : EReal) * f x0 = ((t * a : ℝ) : EReal) := by
      simp [ha, EReal.coe_mul]
    have hright : -(ε : EReal) = ((t * a / 2 : ℝ) : EReal) := by
      simp [ε, EReal.coe_mul, mul_assoc, div_eq_mul_inv]
    simpa [hleft, hright]

  -- Approximate `y` by `z ∈ V` with `k z < ε`.
  have hy_cl : y ∈ closure {z : E | k z < (ε : EReal)} :=
    by
      -- Unfold the `let`-bindings from the approximation lemma to match our local `p,k,kcl`.
      simpa [p, k, kcl] using
        (mem_closure_posHomHull_strictSublevel_of_biconjugate_le_zero (E := E) (f := f) hf hfconv
              hf_closed hf0 hf0_ltTop (y := y) (by simpa using hy) hεpos)
  rcases (mem_closure_iff_nhds).1 hy_cl V hV with ⟨z, hzV, hzk⟩

  -- Perturb to land in `{k < 0}` inside `U`.
  have hkneg : k (z + t • x0) < (0 : EReal) :=
    posHomHull_add_smul_lt_zero (E := E) (f := f) hf hfconv hf_closed hf0
      hf0_ltTop (x0 := x0) (z := z) (ε := ε) (t := t) htpos hzk hx0_mul_lt
  refine ⟨z + t • x0, ?_, ?_⟩
  · exact hVaddW ⟨z, hzV, t • x0, htW, by simp⟩
  · exact hkneg

/-- For a proper convex lower semicontinuous function with positive finite value at zero and
negative infimum on a finite-dimensional Hausdorff locally convex real space, the zero sublevel
of the evaluation biconjugate of its positively homogeneous hull lies in the closed conic hull of
the original zero sublevel. -/
theorem biconjugate_posHomHull_zeroSublevel_subset_closure_coneHull
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    [FiniteDimensional ℝ E] [LocallyConvexSpace ℝ E]
    {f : E → EReal}
    (hf : IsProperExtendedRealFunction f) (hfconv : ERealFunction.IsConvex f)
    (hf_closed : LowerSemicontinuous f)
    (hf0 : (0 : EReal) < f 0) (hf0_ltTop : f 0 < ⊤) (hInf : sInf (Set.range f) < (0 : EReal)) :
    let p := LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ)
    let k : E → EReal := section14_posHomHull f
    let kcl : E → EReal := fenchelConjugateBilin p.flip (fenchelConjugateBilin p k)
    {y : E | kcl y ≤ (0 : EReal)} ⊆
      closure (ConvexCone.hull ℝ {x : E | f x ≤ (0 : EReal)} : Set E) := by
  exact (biconjugate_posHomHull_zeroSublevel_subset_closure_strictSublevel
    hf hfconv hf_closed hf0 hf0_ltTop hInf).trans
    (closure_mono strictSublevel_posHomHull_subset_coneHull_zeroSublevel)

/-- For a proper convex lower semicontinuous function with positive finite value at zero and
negative infimum on a finite-dimensional Hausdorff locally convex real space, the recession
directions of the evaluation biconjugate of its positively homogeneous hull lie in the primal
closure of the recession cone of the hull. -/
theorem recessionCone_biconjugate_posHomHull_subset_closure
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    [FiniteDimensional ℝ E] [LocallyConvexSpace ℝ E]
    {f : E → EReal}
    (hf : IsProperExtendedRealFunction f) (hfconv : ERealFunction.IsConvex f)
    (hf_closed : LowerSemicontinuous f)
    (hf0 : (0 : EReal) < f 0) (hf0_ltTop : f 0 < ⊤) (hInf : sInf (Set.range f) < (0 : EReal)) :
    let p := LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ)
    let k : E → EReal := section14_posHomHull f
    let kcl : E → EReal := fenchelConjugateBilin p.flip (fenchelConjugateBilin p k)
    recessionConeEReal kcl ⊆ closure (recessionConeEReal k) := by
  intro p k kcl
  have hk0 : k 0 = 0 := posHomHull_zero hf0 hf0_ltTop
  have hk_subadd : ∀ x y : E, k (x + y) ≤ k x + k y :=
    posHomHull_subadd hfconv (posHomHull_ne_bot hf hfconv hf_closed hf0)
  have hHull : (ConvexCone.hull ℝ {x : E | f x ≤ (0 : EReal)} : Set E) ⊆ recessionConeEReal k := by
    rw [recessionConeEReal_eq_zeroSublevel_of_subadd k hk0 hk_subadd]
    -- Subadditivity and positive homogeneity make the hull's zero sublevel a convex cone.
    let C : ConvexCone ℝ E :=
      { carrier := {y : E | k y ≤ (0 : EReal)}
        smul_mem' := by
          intro c hc x hx
          change k x ≤ 0 at hx
          change k (c • x) ≤ 0
          have hsmul : k (c • x) = (c : EReal) * k x :=
            section14_posHomHull_smul f hc x
          rw [hsmul]
          simpa only [mul_zero] using
            mul_le_mul_of_nonneg_left hx (EReal.coe_nonneg.mpr hc.le)
        add_mem' := by
          intro x hx y hy
          change k x ≤ 0 at hx
          change k y ≤ 0 at hy
          change k (x + y) ≤ 0
          exact (hk_subadd x y).trans (by simpa only [add_zero] using add_le_add hx hy) }
    change ConvexCone.hull ℝ {x : E | f x ≤ (0 : EReal)} ≤ C
    refine ConvexCone.hull_le_iff.mpr ?_
    intro x hx
    exact (section14_posHomHull_le f x).trans hx
  intro y hy
  -- The recession inequality at zero puts the direction in the biconjugate's zero sublevel.
  have hzero : (0 : E) ∈ effective_domain kcl ∧ kcl 0 ≤ (0 : EReal) :=
    biconjugate_posHomHull_zero_mem_domain_and_le_zero hf hfconv hf_closed hf0 hf0_ltTop
  have hy0 : kcl y ≤ (0 : EReal) :=
    (le_at_zero_of_mem_recessionConeEReal kcl hy hzero.1).trans hzero.2
  exact closure_mono hHull
    (biconjugate_posHomHull_zeroSublevel_subset_closure_coneHull hf hfconv hf_closed
      hf0 hf0_ltTop hInf hy0)

end ERealFunction
