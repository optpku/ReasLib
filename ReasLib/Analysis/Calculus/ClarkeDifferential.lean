/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.ClarkeDirectionalDerivative
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Clarke differential

The Clarke differential consists of continuous linear functionals dominated
in each direction by the Clarke directional derivative. For a locally
Lipschitz real-valued function it is nonempty, convex, and compact in the
weak-* topology. Its maximum evaluation in any direction equals the Clarke
directional derivative there. The module also gives a norm bound from a
Lipschitz bound on a ball and shows that the differential depends only on
the function near the point.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*,
  Section 14.1.
-/

@[expose] public section

noncomputable section

open scoped ClarkeDirectionalDerivative

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The generalized differential (Clarke differential) of `f` at `x` consists of continuous
linear functionals whose value in each direction is bounded above by the extended-real Clarke
directional derivative. If `f` is locally Lipschitz at `x`, these bounds are finite and give the
usual real-valued domination inequalities. Each member is a generalized gradient at `x`. -/
def clarkeDifferential (f : E → ℝ) (x : E) : Set (StrongDual ℝ E) :=
  {ξ | ∀ d : E, (ξ d : EReal) ≤ fᵒ(x; d)}

scoped[ClarkeDifferential] prefix:100 "∂ᶜ " => clarkeDifferential

open scoped ClarkeDifferential

/-- A continuous linear functional belongs to the Clarke differential at `x` exactly when its
value is at most the Clarke directional derivative of `f` at `x` in every direction. -/
theorem mem_clarkeDifferential_iff (f : E → ℝ) (x : E) (ξ : StrongDual ℝ E) :
    ξ ∈ (∂ᶜ f) x ↔ ∀ d : E, (ξ d : EReal) ≤ fᵒ(x; d) := Iff.rfl

/-- The functional with real slope `ξ` lies in the Clarke differential of `f` at `x`
exactly when `ξ * d` is bounded by the Clarke directional derivative in every real direction. -/
theorem mem_clarkeDifferential_real_iff (f : ℝ → ℝ) (x ξ : ℝ) :
    ContinuousLinearMap.toSpanSingleton ℝ ξ ∈ (∂ᶜ f) x ↔
      ∀ d : ℝ, ((ξ * d : ℝ) : EReal) ≤ fᵒ(x; d) := by
  rw [mem_clarkeDifferential_iff]
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]

open Bornology

/-- For a locally Lipschitz function, a continuous linear functional belongs to the Clarke
differential exactly when its evaluation in each direction is bounded by the real-valued Clarke
directional derivative. -/
theorem mem_clarkeDifferential_real_iff_of_locallyLipschitzAt
    (f : E → ℝ) (x : E) (h_local : LocallyLipschitzAt f x) (ξ : StrongDual ℝ E) :
    ξ ∈ (∂ᶜ f) x ↔ ∀ d : E, ξ d ≤ clarkeDirectionalDerivReal f x d := by
  constructor
  · intro hξ d
    -- Transport the defining `EReal` inequality through the local-Lipschitz finiteness bridge.
    have hξd :
        (((ξ d : ℝ) : EReal) ≤ ((clarkeDirectionalDerivReal f x d : ℝ) : EReal)) := by
      simpa [coe_clarkeDirectionalDerivReal_of_locallyLipschitzAt f x d h_local] using
        ((mem_clarkeDifferential_iff f x ξ).1 hξ d)
    exact_mod_cast hξd
  · intro hξ
    -- Repackage the real support inequalities back into the canonical `EReal` definition.
    rw [mem_clarkeDifferential_iff]
    intro d
    have hξd :
        (((ξ d : ℝ) : EReal) ≤ ((clarkeDirectionalDerivReal f x d : ℝ) : EReal)) := by
      exact_mod_cast hξ d
    simpa [coe_clarkeDirectionalDerivReal_of_locallyLipschitzAt f x d h_local] using hξd

/-- For a locally Lipschitz function, the Clarke differential contains a continuous linear
functional attaining the real-valued Clarke directional derivative in any prescribed direction.
Hahn–Banach extends a dominated functional on the span of that direction. -/
theorem exists_mem_clarkeDifferential_eval_eq
    (f : E → ℝ) (x d : E) (h_local : LocallyLipschitzAt f x) :
    ∃ ξ : StrongDual ℝ E, ξ ∈ (∂ᶜ f) x ∧ ξ d = clarkeDirectionalDerivReal f x d := by
  let N : E → ℝ := fun y ↦ clarkeDirectionalDerivReal f x y
  have hN_zero : N 0 = 0 :=
    clarkeDirectionalDerivReal_zero_of_locallyLipschitzAt (f := f) (x := x) h_local
  have hN_hom : ∀ c : ℝ, 0 < c → ∀ y, N (c • y) = c * N y := by
    intro c hc y
    -- Positive homogeneity is needed for Hahn–Banach.
    have hhom :
        fᵒ(x; c • y) = c * fᵒ(x; y) :=
      clarkeDirectionalDerivative_posHomogeneous (f := f) (x := x) h_local y c hc.le
    have hhom' : (((N (c • y) : ℝ) : EReal) = ((c * N y : ℝ) : EReal)) := by
      simpa
        [N, coe_clarkeDirectionalDerivReal_of_locallyLipschitzAt f x (c • y) h_local,
          coe_clarkeDirectionalDerivReal_of_locallyLipschitzAt f x y h_local]
        using hhom
    exact_mod_cast hhom'
  have hN_add : ∀ y z, N (y + z) ≤ N y + N z := by
    intro y z
    exact clarkeDirectionalDerivReal_subadditive (f := f) (x := x) h_local y z
  have hsingleton : ∀ c : ℝ, c • d = 0 → c • N d = 0 := by
    intro c hc
    rcases smul_eq_zero.mp hc with hc0 | hd0
    · simp [hc0]
    · have hNd0 : N d = 0 := by
        subst hd0
        simpa [N] using hN_zero
      simp [hNd0]
  let pmap : E →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton' d (N d) hsingleton
  have hpmap_le : ∀ y : pmap.domain, pmap y ≤ N y := by
    intro y
    rcases y with ⟨y, hy⟩
    change pmap ⟨y, hy⟩ ≤ N y
    rcases Submodule.mem_span_singleton.mp hy with ⟨a, rfl⟩
    have ha_mem : a • d ∈ Submodule.span ℝ ({d} : Set E) :=
      Submodule.mem_span_singleton.2 ⟨a, rfl⟩
    -- Domination on the span follows from the signed scalar inequality.
    have hpmap_eval : pmap ⟨a • d, ha_mem⟩ = ((RingHom.id ℝ) a) • N d := by
      change (LinearPMap.mkSpanSingleton' d (N d) hsingleton) ⟨a • d, ha_mem⟩ =
        ((RingHom.id ℝ) a) • N d
      exact LinearPMap.mkSpanSingleton'_apply d (N d) hsingleton a ha_mem
    have hscalar : ((RingHom.id ℝ) a) • N d ≤ N (a • d) := by
      simpa [smul_eq_mul] using
        smul_clarkeDirectionalDerivReal_le_of_locallyLipschitzAt (f := f) (x := x) (d := d)
          h_local a
    rw [hpmap_eval]
    exact hscalar
  obtain ⟨g, hg_eq, hg_le⟩ := exists_extension_of_le_sublinear pmap N hN_hom hN_add hpmap_le
  rcases locallyLipschitzAt_iff.mp h_local with ⟨ε, hε, K, hK⟩
  have hg_norm : ∀ y, ‖g y‖ ≤ (K : ℝ) * ‖y‖ := by
    intro y
    have hgy_upper : g y ≤ N y := hg_le y
    have hgy_lower : -((K : ℝ) * ‖y‖) ≤ g y := by
      -- Apply the domination inequality to `-y` and combine it with the Lipschitz bound.
      have hneg : -g y ≤ N (-y) := by
        simpa [N] using hg_le (-y)
      have hneg_bound :
          N (-y) ≤ (K : ℝ) * ‖y‖ := by
        have habs :=
          clarkeDirectionalDerivative_abs_le (f := f) (x := x) (d := -y) K ⟨ε, hε, hK⟩
        simpa [N] using (abs_le.mp habs).2
      linarith [hneg, hneg_bound]
    have hgy_upper' : g y ≤ (K : ℝ) * ‖y‖ := by
      have habs :=
        clarkeDirectionalDerivative_abs_le (f := f) (x := x) (d := y) K ⟨ε, hε, hK⟩
      have hbound : N y ≤ (K : ℝ) * ‖y‖ := by
        simpa [N] using (abs_le.mp habs).2
      exact le_trans hgy_upper hbound
    simpa [Real.norm_eq_abs] using abs_le.mpr ⟨hgy_lower, hgy_upper'⟩
  let ξ : StrongDual ℝ E := g.mkContinuous (K : ℝ) hg_norm
  have hξ_mem : ξ ∈ (∂ᶜ f) x := by
    -- The continuous Hahn-Banach extension satisfies the Clarke support inequalities everywhere.
    refine (mem_clarkeDifferential_real_iff_of_locallyLipschitzAt
      (f := f) (x := x) h_local ξ).2 ?_
    intro y
    simpa [ξ, N] using hg_le y
  have hξ_eval : ξ d = N d := by
    have hd_mem : d ∈ pmap.domain := by
      exact Submodule.mem_span_singleton_self d
    have hd_eq : g d = pmap ⟨d, hd_mem⟩ := hg_eq ⟨d, hd_mem⟩
    have hpmap_d : pmap ⟨d, hd_mem⟩ = N d := by
      exact LinearPMap.mkSpanSingleton'_apply_self d (N d) hsingleton hd_mem
    simpa [ξ] using hd_eq.trans hpmap_d
  exact ⟨ξ, hξ_mem, hξ_eval⟩

/-- If `f` is `K`-Lipschitz on a positive-radius closed ball centered at `x`, every element
of the Clarke differential at `x` has operator norm at most `K`. -/
theorem norm_le_of_mem_clarkeDifferential_of_closedBallLipschitz
    (f : E → ℝ) (x : E) (K : NNReal) {ξ : StrongDual ℝ E}
    (hK : ∃ ε : ℝ, (0 : ℝ) < ε ∧ LipschitzOnWith K f (Metric.closedBall x ε))
    (hξ : ξ ∈ (∂ᶜ f) x) :
    ‖ξ‖ ≤ (K : ℝ) := by
  let N : E → ℝ := fun d ↦ clarkeDirectionalDerivReal f x d
  have h_local : LocallyLipschitzAt f x := locallyLipschitzAt_of_closedBall hK
  have hξ_real :
      ∀ d : E, ξ d ≤ N d :=
    (mem_clarkeDifferential_real_iff_of_locallyLipschitzAt (f := f) (x := x) h_local ξ).1 hξ
  -- Bound each evaluation by comparing both `d` and `-d` with the same Lipschitz witness.
  refine ContinuousLinearMap.opNorm_le_bound _ K.2 ?_
  intro d
  have hupper : ξ d ≤ (K : ℝ) * ‖d‖ := by
    have habs := clarkeDirectionalDerivative_abs_le (f := f) (x := x) (d := d) K hK
    exact le_trans (hξ_real d) (by simpa [N] using (abs_le.mp habs).2)
  have hlower : -((K : ℝ) * ‖d‖) ≤ ξ d := by
    have hneg : -ξ d ≤ N (-d) := by
      simpa [N] using hξ_real (-d)
    have habs := clarkeDirectionalDerivative_abs_le (f := f) (x := x) (d := -d) K hK
    have hneg_bound : N (-d) ≤ (K : ℝ) * ‖d‖ := by
      simpa [N] using (abs_le.mp habs).2
    linarith
  simpa [Real.norm_eq_abs] using abs_le.mpr ⟨hlower, hupper⟩

/-- For a locally Lipschitz function, the weak-* image of the Clarke differential is the
intersection of the evaluation halfspaces bounded by the real-valued Clarke directional
derivative in each direction. -/
theorem toWeakDual_mem_image_clarkeDifferential_iff_of_locallyLipschitzAt
    (f : E → ℝ) (x : E) (h_local : LocallyLipschitzAt f x) (η : WeakDual ℝ E) :
    η ∈ StrongDual.toWeakDual '' (∂ᶜ f) x ↔
      ∀ d : E, η d ≤ clarkeDirectionalDerivReal f x d := by
  constructor
  · rintro ⟨ξ, hξ, rfl⟩ d
    -- Forgetting the norm topology does not change the evaluation inequalities.
    simpa using
      (mem_clarkeDifferential_real_iff_of_locallyLipschitzAt (f := f) (x := x) h_local ξ).1 hξ d
  · intro hη
    let ξ : StrongDual ℝ E := WeakDual.toStrongDual η
    have hξ_mem : ξ ∈ (∂ᶜ f) x := by
      -- Convert the weak-dual point back to the strong dual using the defining inequalities.
      refine (mem_clarkeDifferential_real_iff_of_locallyLipschitzAt
        (f := f) (x := x) h_local ξ).2 ?_
      intro d
      simpa [ξ] using hη d
    exact ⟨ξ, hξ_mem, rfl⟩

/-- The Clarke differential of a function locally Lipschitz at `x` is nonempty at `x`. -/
theorem clarkeDifferential_nonempty_of_locallyLipschitzAt
    (f : E → ℝ) (x : E) (h_local : LocallyLipschitzAt f x) :
    ((∂ᶜ f) x).Nonempty := by
  -- Use the Hahn-Banach attaining functional in the zero direction to witness nonemptiness.
  rcases exists_mem_clarkeDifferential_eval_eq
      (f := f) (x := x) (d := 0) h_local with ⟨ξ, hξ, _⟩
  exact ⟨ξ, hξ⟩

/-- The Clarke differential of a function locally Lipschitz at `x` is convex at `x`. -/
theorem convex_clarkeDifferential_of_locallyLipschitzAt
    (f : E → ℝ) (x : E) (h_local : LocallyLipschitzAt f x) :
    Convex ℝ ((∂ᶜ f) x) := by
  intro ξ hξ η hη a b ha hb hab
  refine (mem_clarkeDifferential_real_iff_of_locallyLipschitzAt
    (f := f) (x := x) h_local (a • ξ + b • η)).2 ?_
  intro d
  -- Convexity is pointwise: each evaluation remains below the same support bound.
  have hξd :
      ξ d ≤ clarkeDirectionalDerivReal f x d :=
    (mem_clarkeDifferential_real_iff_of_locallyLipschitzAt
      (f := f) (x := x) h_local ξ).1 hξ d
  have hηd :
      η d ≤ clarkeDirectionalDerivReal f x d :=
    (mem_clarkeDifferential_real_iff_of_locallyLipschitzAt
      (f := f) (x := x) h_local η).1 hη d
  calc
    (a • ξ + b • η) d = a * ξ d + b * η d := by simp [smul_eq_mul]
    _ ≤ a * clarkeDirectionalDerivReal f x d + b * clarkeDirectionalDerivReal f x d := by
      gcongr
    _ = (a + b) * clarkeDirectionalDerivReal f x d := by ring
    _ = clarkeDirectionalDerivReal f x d := by simp [hab]

/-- The Clarke differential of a function locally Lipschitz at `x` is weak-* compact,
expressed as compactness of its image in `WeakDual ℝ E`. -/
theorem isCompact_toWeakDual_image_clarkeDifferential_of_locallyLipschitzAt
    (f : E → ℝ) (x : E) (h_local : LocallyLipschitzAt f x) :
    IsCompact (StrongDual.toWeakDual '' (∂ᶜ f) x) := by
  let S : Set (WeakDual ℝ E) := StrongDual.toWeakDual '' (∂ᶜ f) x
  rcases locallyLipschitzAt_iff.mp h_local with ⟨ε, hε, K, hK⟩
  have hclosed : IsClosed S := by
    -- Identify the weak-* image with an intersection of evaluation halfspaces.
    have hrepr :
        S = ⋂ d : E, {η : WeakDual ℝ E | η d ≤ clarkeDirectionalDerivReal f x d} := by
      ext η
      simp [S, toWeakDual_mem_image_clarkeDifferential_iff_of_locallyLipschitzAt
        (f := f) (x := x) h_local η]
    rw [hrepr]
    exact isClosed_iInter fun d => isClosed_Iic.preimage (WeakDual.eval_continuous d)
  have hbounded : IsBounded S := by
    rw [← WeakDual.isBounded_toWeakDual_preimage_iff_isBounded]
    change IsBounded
      (StrongDual.toWeakDual ⁻¹' (StrongDual.toWeakDual '' (∂ᶜ f) x))
    rw [Set.preimage_image_eq _ StrongDual.toWeakDual.injective, isBounded_iff_forall_norm_le]
    exact ⟨(K : ℝ), fun ξ hξ ↦
      norm_le_of_mem_clarkeDifferential_of_closedBallLipschitz f x K ⟨ε, hε, hK⟩ hξ⟩
  exact WeakDual.isCompact_of_bounded_of_closed hbounded hclosed

/-- For a locally Lipschitz function, the real-valued Clarke directional derivative in any
direction is the greatest evaluation of elements of the Clarke differential in that direction. -/
theorem isGreatest_eval_clarkeDifferential
    (f : E → ℝ) (x d : E) (h_local : LocallyLipschitzAt f x) :
    IsGreatest
      ((fun ξ : StrongDual ℝ E ↦ ξ d) '' (∂ᶜ f) x)
      (clarkeDirectionalDerivReal f x d) := by
  rcases exists_mem_clarkeDifferential_eval_eq
      (f := f) (x := x) (d := d) h_local with ⟨ξ, hξ, hξd⟩
  refine ⟨⟨ξ, hξ, hξd⟩, ?_⟩
  intro y hy
  rcases hy with ⟨η, hη, rfl⟩
  -- The attaining functional gives membership, and every other generalized gradient lies below it.
  exact
    (mem_clarkeDifferential_real_iff_of_locallyLipschitzAt
      (f := f) (x := x) h_local η).1 hη d

/-- If two scalar fields agree on a closed ball around `x`,
then their Clarke differentials at `x` also coincide. -/
theorem clarkeDifferential_eq_of_eqOn_closedBall
    {f g : E → ℝ} {x : E} {ε : ℝ}
    (hε : 0 < ε)
    (hEq : Set.EqOn f g (Metric.closedBall x ε)) :
    clarkeDifferential f x = clarkeDifferential g x := by
  ext ξ
  rw [mem_clarkeDifferential_iff, mem_clarkeDifferential_iff]
  constructor
  · intro hξ d
    simpa [clarkeDirectionalDeriv_eq_of_eqOn_closedBall (x := x) (d := d) hε hEq] using hξ d
  · intro hξ d
    simpa [clarkeDirectionalDeriv_eq_of_eqOn_closedBall (x := x) (d := d) hε hEq] using hξ d
