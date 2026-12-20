/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.Subdifferential.Frechet.InnerProduct.WithTop
public import ReasLib.Analysis.Calculus.Subdifferential.Limiting.InnerProduct.EReal
public import Mathlib.Algebra.Order.WithTop.Untop0
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Topology.Semicontinuity.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import ReasLib.Analysis.Calculus.Gradient.ContDiff
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Limiting subgradient calculus on the effective domain

For a function with values in the reals extended by positive infinity,
limiting subgradients on the effective domain are limits of Fréchet
subgradients at points whose finite objective values converge in the reals
to the base value.

For two block functions that are lower semicontinuous at their respective
base points, the limiting subdifferential of the separable sum on the
Hilbert product has the two block subdifferentials as its Cartesian
factors. On a complete real inner-product space, adding a continuously
differentiable real term translates the limiting subdifferential by
its gradient.
-/

public section

open Filter
open scoped RealInnerProductSpace Topology

namespace Subdifferential

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The separable sum of two block objectives on the `L²` product. -/
private def separable (f : E → WithTop ℝ) (g : F → WithTop ℝ) : WithLp 2 (E × F) → WithTop ℝ :=
  fun p ↦ f (WithLp.ofLp p).1 + g (WithLp.ofLp p).2

/-- The Fréchet subdifferential of a separable sum is the
product of the block Fréchet subdifferentials. -/
private lemma mem_frechet_separable_iff {f : E → WithTop ℝ} {g : F → WithTop ℝ}
    {p v : WithLp 2 (E × F)} :
    v ∈ frechet (WithBot.some ∘ separable f g) p ↔
      (WithLp.ofLp v).1 ∈ frechet (WithBot.some ∘ f) (WithLp.ofLp p).1 ∧
      (WithLp.ofLp v).2 ∈ frechet (WithBot.some ∘ g) (WithLp.ofLp p).2 := by
  simp only [mem_frechet_withTop_iff, separable, WithTop.add_lt_top]
  constructor
  · -- Restrict the joint support to each axis and cancel the finite frozen value.
    rintro ⟨⟨hf, hg⟩, hs⟩
    refine ⟨⟨hf, ?_⟩, ⟨hg, ?_⟩⟩
    · intro ε hε
      have ha : Tendsto (fun x ↦ WithLp.toLp 2 (x, (WithLp.ofLp p).2))
          (𝓝 (WithLp.ofLp p).1) (𝓝 p) :=
        (WithLp.prod_continuous_toLp 2 E F).continuousAt.tendsto.comp
          (tendsto_id.prodMk_nhds tendsto_const_nhds)
      filter_upwards [ha.eventually (hs ε hε)] with z hz
      rw [← WithLp.toLp_ofLp 2 p, ← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self,
        WithLp.norm_toLp_fst, WithLp.prod_inner_apply] at hz
      simp only [inner_zero_right, add_zero] at hz
      rw [add_right_comm] at hz
      exact (WithTop.add_le_add_iff_right (ne_of_lt hg)).mp hz
    · intro ε hε
      have ha : Tendsto (fun y ↦ WithLp.toLp 2 ((WithLp.ofLp p).1, y))
          (𝓝 (WithLp.ofLp p).2) (𝓝 p) :=
        (WithLp.prod_continuous_toLp 2 E F).continuousAt.tendsto.comp
          (tendsto_const_nhds.prodMk_nhds tendsto_id)
      filter_upwards [ha.eventually (hs ε hε)] with z hz
      rw [← WithLp.toLp_ofLp 2 p, ← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self,
        WithLp.norm_toLp_snd, WithLp.prod_inner_apply] at hz
      simp only [inner_zero_right, zero_add, add_assoc] at hz
      exact (WithTop.add_le_add_iff_left (ne_of_lt hf)).mp hz
  · -- Add the block supports; both projected increments are bounded by the joint norm.
    rintro ⟨⟨hf, hs⟩, ⟨hg, ht⟩⟩
    refine ⟨⟨hf, hg⟩, ?_⟩
    intro ε hε
    have hhalf : 0 < ε / 2 := half_pos hε
    have hp₁ : Tendsto WithLp.fst (𝓝 p) (𝓝 (WithLp.ofLp p).1) :=
      (WithLp.continuous_fst 2 E F).continuousAt
    have hp₂ : Tendsto WithLp.snd (𝓝 p) (𝓝 (WithLp.ofLp p).2) :=
      (WithLp.continuous_snd 2 E F).continuousAt
    filter_upwards [hp₁.eventually (hs _ hhalf), hp₂.eventually (ht _ hhalf)] with z hz hw
    have hb₁ : ‖(WithLp.ofLp z).1 - (WithLp.ofLp p).1‖ ≤ ‖z - p‖ :=
      WithLp.norm_fst_le E (z - p)
    have hb₂ : ‖(WithLp.ofLp z).2 - (WithLp.ofLp p).2‖ ≤ ‖z - p‖ :=
      WithLp.norm_snd_le E (z - p)
    have herror : ⟪v, z - p⟫ - ε * ‖z - p‖ ≤
        (⟪(WithLp.ofLp v).1, (WithLp.ofLp z).1 - (WithLp.ofLp p).1⟫ -
          ε / 2 * ‖(WithLp.ofLp z).1 - (WithLp.ofLp p).1‖) +
        (⟪(WithLp.ofLp v).2, (WithLp.ofLp z).2 - (WithLp.ofLp p).2⟫ -
          ε / 2 * ‖(WithLp.ofLp z).2 - (WithLp.ofLp p).2‖) := by
      rw [WithLp.prod_inner_apply, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub]
      linarith [mul_le_mul_of_nonneg_left hb₁ hhalf.le, mul_le_mul_of_nonneg_left hb₂ hhalf.le]
    have h := add_le_add hz hw
    rw [add_add_add_comm, ← WithTop.coe_add] at h
    exact (add_le_add_right (WithTop.coe_le_coe.mpr herror) _).trans h

/-- Along finite values, the lifted value coordinate
converges exactly when the corresponding real values converge. -/
private lemma tendsto_lifted_values_iff {ι : Type*} {l : Filter ι} {a : ι → WithTop ℝ}
    {b : WithTop ℝ} (ha : ∀ k, a k < ⊤) (hb : b < ⊤) :
    @Tendsto ι EReal (WithBot.some ∘ a) l (𝓝 (WithBot.some b)) ↔
      Tendsto (fun k ↦ (a k).untop₀) l (𝓝 b.untop₀) := by
  -- Factor the value coordinate through the topological embedding `ℝ → EReal`.
  have hcoe {c : WithTop ℝ} (hc : c < ⊤) : (c.untop₀ : EReal) = WithBot.some c :=
    congrArg WithBot.some (WithTop.coe_untop₀_of_ne_top hc.ne)
  have hseq : (WithBot.some ∘ a : ι → EReal) = fun k ↦ ((a k).untop₀ : EReal) :=
    funext fun k ↦ (hcoe (ha k)).symm
  rw [hseq, ← hcoe hb]
  exact EReal.tendsto_coe

/-- At a finite base value, limiting subgradients have
Fréchet witnesses whose finite objective values converge in `ℝ`. -/
theorem mem_limitingOnDomain_real_iff {σ : E → WithTop ℝ} {x v : E} :
    v ∈ limitingOnDomain σ x ↔ σ x < ⊤ ∧ ∃ points subgradients : ℕ → E,
      (∀ k, subgradients k ∈ frechet (WithBot.some ∘ σ) (points k)) ∧
      Tendsto points atTop (𝓝 x) ∧
      Tendsto (fun k ↦ (σ (points k)).untop₀) atTop (𝓝 (σ x).untop₀) ∧
      Tendsto subgradients atTop (𝓝 v) := by
  -- Use the domain guard at the limit and Fréchet membership at every witness point.
  rw [mem_limitingOnDomain_iff, mem_limiting_iff]
  refine and_congr_right fun hx ↦ ?_
  refine exists_congr fun p ↦ exists_congr fun q ↦ ?_
  refine and_congr_right fun hq ↦ and_congr_right fun _ ↦ ?_
  exact and_congr
    (tendsto_lifted_values_iff (fun k ↦ (mem_frechet_withTop_iff.mp (hq k)).1) hx) Iff.rfl

/-- A lower semicontinuous objective gives eventual real
lower bounds along any convergent family of finite objective values. -/
private lemma eventually_lt_untop₀ {X ι : Type*} [TopologicalSpace X]
    {l : Filter ι} {p : ι → X} {x : X}
    {f : X → WithTop ℝ} (hf : LowerSemicontinuousAt f x) (hp : Tendsto p l (𝓝 x))
    (hfin : ∀ k, f (p k) < ⊤) (hx : f x < ⊤) {r : ℝ} (hr : r < (f x).untop₀) :
    ∀ᶠ k in l, r < (f (p k)).untop₀ := by
  -- Pull back the strict lower bound and remove the coercion at finite values.
  have hr' : (r : WithTop ℝ) < f x :=
    (WithTop.coe_lt_coe.mpr hr).trans_eq (WithTop.coe_untop₀_of_ne_top hx.ne)
  filter_upwards [hp.eventually (lowerSemicontinuousAt_iff.mp hf _ hr')] with k hk
  exact WithTop.coe_lt_coe.mp (hk.trans_le (WithTop.coe_untop₀_of_ne_top (hfin k).ne).ge)

/-- A convergent sum and separate eventual lower
bounds force convergence of the first summand to its lower limit candidate. -/
private lemma tendsto_of_add_of_eventually_lt {ι : Type*} {l : Filter ι} {a b : ι → ℝ}
    {A B : ℝ} (hab : Tendsto (fun k ↦ a k + b k) l (𝓝 (A + B)))
    (ha : ∀ r < A, ∀ᶠ k in l, r < a k) (hb : ∀ r < B, ∀ᶠ k in l, r < b k) :
    Tendsto a l (𝓝 A) := by
  -- An upper bound for the sum and a lower bound for `b` give an upper bound for `a`.
  refine tendsto_order.mpr ⟨ha, ?_⟩
  intro r hr
  have hsum : A + B < A + B + (r - A) / 2 := by linarith
  have hsecond : B - (r - A) / 2 < B := by linarith
  filter_upwards [(tendsto_order.mp hab).2 _ hsum, hb _ hsecond] with k hk hbk
  linarith

/-- For finite summands, the real value of the sum
converges exactly when the sum of the real values converges. -/
private lemma tendsto_untop₀_add_iff {ι : Type*} {l : Filter ι} {a b : ι → WithTop ℝ}
    {A B : WithTop ℝ} (ha : ∀ k, a k < ⊤) (hb : ∀ k, b k < ⊤) (hA : A < ⊤) (hB : B < ⊤) :
    Tendsto (fun k ↦ (a k + b k).untop₀) l (𝓝 (A + B).untop₀) ↔
      Tendsto (fun k ↦ (a k).untop₀ + (b k).untop₀) l (𝓝 (A.untop₀ + B.untop₀)) := by
  -- Normalize the sum once for the entire family and once for its limit.
  have hseq : (fun k ↦ (a k + b k).untop₀) = fun k ↦ (a k).untop₀ + (b k).untop₀ :=
    funext fun k ↦ WithTop.untop₀_add (ha k).ne (hb k).ne
  rw [hseq, WithTop.untop₀_add hA.ne hB.ne]

/-- If both block functions are lower semicontinuous at their base points, the
domain-guarded limiting subdifferential of their separable sum is the product of
the two block subdifferentials in block coordinates. -/
theorem limitingOnDomain_separable {f : E → WithTop ℝ} {g : F → WithTop ℝ}
    {x : E} {y : F} (hf : LowerSemicontinuousAt f x) (hg : LowerSemicontinuousAt g y) :
    WithLp.ofLp '' limitingOnDomain (fun p : WithLp 2 (E × F) ↦
      f (WithLp.ofLp p).1 + g (WithLp.ofLp p).2) (WithLp.toLp 2 (x, y)) =
      limitingOnDomain f x ×ˢ limitingOnDomain g y := by
  change WithLp.ofLp '' limitingOnDomain (separable f g) (WithLp.toLp 2 (x, y)) = _
  ext u
  have hu : u ∈ WithLp.ofLp '' limitingOnDomain (separable f g) (WithLp.toLp 2 (x, y)) ↔
      WithLp.toLp 2 u ∈ limitingOnDomain (separable f g) (WithLp.toLp 2 (x, y)) := by
    exact (WithLp.equiv 2 (E × F)).apply_symm_apply u ▸
      (WithLp.equiv 2 (E × F)).injective.mem_set_image
  rw [hu, Set.mem_prod, mem_limitingOnDomain_real_iff, mem_limitingOnDomain_real_iff,
    mem_limitingOnDomain_real_iff]
  constructor
  · -- Project the witnesses and use lower semicontinuity to split the value limit.
    rintro ⟨hxy, p, q, hq, hp, hval, hqv⟩
    obtain ⟨hx, hy⟩ := WithTop.add_lt_top.mp hxy
    have hblock k := mem_frechet_separable_iff.mp (hq k)
    have hfin₁ k := (mem_frechet_withTop_iff.mp (hblock k).1).1
    have hfin₂ k := (mem_frechet_withTop_iff.mp (hblock k).2).1
    have hp₁ : Tendsto (WithLp.fst ∘ p) atTop (𝓝 x) :=
      (WithLp.continuous_fst 2 E F).continuousAt.tendsto.comp hp
    have hp₂ : Tendsto (WithLp.snd ∘ p) atTop (𝓝 y) :=
      (WithLp.continuous_snd 2 E F).continuousAt.tendsto.comp hp
    have hl₁ := fun r hr ↦ eventually_lt_untop₀ hf hp₁ hfin₁ hx (r := r) hr
    have hl₂ := fun r hr ↦ eventually_lt_untop₀ hg hp₂ hfin₂ hy (r := r) hr
    have hsum : Tendsto (fun k ↦ (f (WithLp.fst (p k))).untop₀ +
        (g (WithLp.snd (p k))).untop₀) atTop (𝓝 ((f x).untop₀ + (g y).untop₀)) :=
      (tendsto_untop₀_add_iff hfin₁ hfin₂ hx hy).mp hval
    have hsum' : Tendsto (fun k ↦ (g (WithLp.snd (p k))).untop₀ +
        (f (WithLp.fst (p k))).untop₀) atTop (𝓝 ((g y).untop₀ + (f x).untop₀)) := by
      simpa only [add_comm] using hsum
    exact ⟨⟨hx, WithLp.fst ∘ p, WithLp.fst ∘ q, fun k ↦ (hblock k).1, hp₁,
      tendsto_of_add_of_eventually_lt hsum hl₁ hl₂,
      (WithLp.continuous_fst 2 E F).continuousAt.tendsto.comp hqv⟩,
      ⟨hy, WithLp.snd ∘ p, WithLp.snd ∘ q, fun k ↦ (hblock k).2, hp₂,
      tendsto_of_add_of_eventually_lt hsum' hl₂ hl₁,
      (WithLp.continuous_snd 2 E F).continuousAt.tendsto.comp hqv⟩⟩
  · -- Pair the two witnessing sequences at each common index and add their values.
    rintro ⟨⟨hx, p, v, hv, hp, hfv, hvv⟩, ⟨hy, q, w, hw, hq, hgv, hww⟩⟩
    have hto := (WithLp.prod_continuous_toLp 2 E F).continuousAt (x := (x, y))
    have htu := (WithLp.prod_continuous_toLp 2 E F).continuousAt (x := (u.1, u.2))
    refine ⟨WithTop.add_lt_top.mpr ⟨hx, hy⟩, fun k ↦ WithLp.toLp 2 (p k, q k),
      fun k ↦ WithLp.toLp 2 (v k, w k), fun k ↦ mem_frechet_separable_iff.mpr ⟨hv k, hw k⟩,
      hto.tendsto.comp (hp.prodMk_nhds hq), ?_, htu.tendsto.comp (hvv.prodMk_nhds hww)⟩
    have hfin₁ k := (mem_frechet_withTop_iff.mp (hv k)).1
    have hfin₂ k := (mem_frechet_withTop_iff.mp (hw k)).1
    exact (tendsto_untop₀_add_iff hfin₁ hfin₂ hx hy).mpr (hfv.add hgv)

/-- Adding a real `C¹` perturbation translates the
domain-guarded limiting subdifferential by the gradient. -/
theorem limitingOnDomain_add_smooth [CompleteSpace E] (σ : E → WithTop ℝ)
    {h : E → ℝ} (hh : ContDiff ℝ 1 h) (x : E) :
    limitingOnDomain (fun z ↦ σ z + (h z : WithTop ℝ)) x =
      (fun v ↦ gradient h x + v) '' limitingOnDomain σ x := by
  have hd (z : E) : HasGradientAt h (gradient h z) z :=
    (hh.differentiable one_ne_zero z).hasGradientAt
  have hc : ContinuousAt (gradient h) x := hh.contDiffAt.continuousAt_gradient one_ne_zero
  have hreal {z : E} (hz : σ z < ⊤) :
      (σ z + (h z : WithTop ℝ)).untop₀ = (σ z).untop₀ + h z := by
    rw [WithTop.untop₀_add hz.ne WithTop.coe_ne_top, WithTop.untop₀_coe]
  ext v
  rw [Set.mem_image]
  constructor
  · -- Subtract the gradient and perturbation value along the same witness sequence.
    rw [mem_limitingOnDomain_real_iff]
    rintro ⟨hx, p, q, hq, hp, hval, hqv⟩
    have hx' := (WithTop.add_lt_top.mp hx).1
    have hv k := (mem_frechet_add_real_iff (hd (p k))).mp (hq k)
    have hfin k := (mem_frechet_withTop_iff.mp (hv k)).1
    refine ⟨v - gradient h x, mem_limitingOnDomain_real_iff.mpr
      ⟨hx', p, fun k ↦ q k - gradient h (p k), hv, hp, ?_,
        hqv.sub (hc.tendsto.comp hp)⟩, ?_⟩
    · simpa only [hreal hx', fun k ↦ hreal (hfin k), add_sub_cancel_right, Function.comp_apply]
        using hval.sub (hh.continuous.continuousAt.tendsto.comp hp)
    · rw [add_comm, sub_add_cancel]
  · -- Conversely add the perturbation and use continuity of its gradient.
    rintro ⟨w, hw, rfl⟩
    obtain ⟨hx, p, q, hq, hp, hval, hqv⟩ := mem_limitingOnDomain_real_iff.mp hw
    have hfin k := (mem_frechet_withTop_iff.mp (hq k)).1
    refine mem_limitingOnDomain_real_iff.mpr ⟨WithTop.add_lt_top.mpr ⟨hx, WithTop.coe_lt_top _⟩,
      p, fun k ↦ gradient h (p k) + q k, ?_,
      hp, ?_, (hc.tendsto.comp hp).add hqv⟩
    · intro k
      apply (mem_frechet_add_real_iff (hd (p k))).mpr
      simpa only [add_comm (gradient h (p k)), add_sub_cancel_right] using hq k
    · simpa only [hreal hx, fun k ↦ hreal (hfin k), Function.comp_apply]
        using hval.add (hh.continuous.continuousAt.tendsto.comp hp)

end Subdifferential
