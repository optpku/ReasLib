/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform convexity and power moduli

A lower bound on the midpoint Jensen gap of a convex function yields a
uniform convexity inequality for arbitrary convex weights. On bounded convex
sets in a real inner product space, composing the norm with a continuous,
strictly increasing, strictly convex profile on the nonnegative ray yields
a uniformly convex function. Taking a pointwise maximum preserves a common
uniform or strong convexity modulus.

For degree `p`, the module uses the power modulus `r ↦ (σ / p) * r^p`.
When the positive coefficients giving whole-space uniform convexity form a
nonempty bounded set, their supremum is the positive degree-`p` parameter.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator
  Theory in Hilbert Spaces*, Chapter 10.
* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*,
  Chapters 3 and 4.
-/

public section

open Set

/-- The normalized degree-`p` modulus `r ↦ (1 / p) * σp * r^p` for uniform convexity. -/
noncomputable abbrev uniformConvexPowerModulus (σp p : ℝ) : ℝ → ℝ :=
  fun r ↦ (1 / p) * σp * Real.rpow r p

/-- A convex function with midpoint Jensen gap at least half of a nonnegative modulus
is uniformly convex with that modulus. -/
theorem ConvexOn.uniformConvexOn_of_midpoint
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} {f : E → ℝ} {ψ : ℝ → ℝ} (hf : ConvexOn ℝ C f)
    (hψ : ∀ r, 0 ≤ ψ r)
    (hmid : ∀ ⦃x y : E⦄, x ∈ C → y ∈ C →
      f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ≤ (f x + f y) / 2 - ψ ‖x - y‖ / 2) :
    UniformConvexOn C ψ f := by
  have ordered : ∀ ⦃x y : E⦄, x ∈ C → y ∈ C → ∀ ⦃a b : ℝ⦄,
      0 ≤ a → a ≤ b → a + b = 1 →
      f (a • x + b • y) ≤ a * f x + b * f y - a * b * ψ ‖x - y‖ := by
    intro x y hx hy a b ha hab hsum
    let m := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
    have hm : m ∈ C := hf.1 hx hy (by norm_num) (by norm_num) (by norm_num)
    have hrepr : (2 * a) • m + (b - a) • y = a • x + b • y := by
      simp only [m, smul_add, smul_smul, add_assoc, ← add_smul]
      rw [show 2 * a * (1 / 2) = a by ring, show a + (b - a) = b by ring]
    have hconv := hf.2 hm hy (show 0 ≤ 2 * a by linarith) (sub_nonneg.mpr hab)
      (show 2 * a + (b - a) = 1 by linarith)
    rw [hrepr] at hconv
    simp only [smul_eq_mul] at hconv
    have hgap := mul_le_mul_of_nonneg_left (hmid hx hy) (show 0 ≤ 2 * a by linarith)
    change 2 * a * f m ≤ _ at hgap
    have hmul : a * b ≤ a := by
      simpa using mul_le_mul_of_nonneg_left (show b ≤ 1 by linarith) ha
    have hloss := mul_le_mul_of_nonneg_right hmul (hψ ‖x - y‖)
    linarith only [hconv, hgap, hloss]
  refine ⟨hf.1, ?_⟩
  intro x hx y hy a b ha hb hab
  rcases le_total a b with h | h
  · simpa only [smul_eq_mul] using ordered hx hy ha h hab
  · simpa only [smul_eq_mul, add_comm, mul_comm b a, norm_sub_rev y x] using
      ordered hy hx hb h (by linarith : b + a = 1)

/-- A continuous, strictly increasing, strictly convex scalar profile on the nonnegative
ray, composed with the norm, is uniformly convex on each bounded convex subset of a real
inner-product space, with a modulus positive at every nonzero argument. -/
theorem exists_uniformConvexOn_comp_norm
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {C : Set H}
    (g : ℝ → ℝ) (hg_cont : ContinuousOn g (Ici 0)) (hg_mono : StrictMonoOn g (Ici 0))
    (hg_conv : StrictConvexOn ℝ (Ici 0) g)
    (hC_bounded : Bornology.IsBounded C) (hC_convex : Convex ℝ C) :
    ∃ ψ : ℝ → ℝ, (∀ ⦃r : ℝ⦄, r ≠ 0 → 0 < ψ r) ∧
      UniformConvexOn C ψ (fun x : H ↦ g ‖x‖) := by
  classical
  have hnorm := convexOn_norm hC_convex
  have hconv : ConvexOn ℝ C (fun x : H ↦ g ‖x‖) := by
    refine ⟨hC_convex, ?_⟩
    intro x hx y hy a b ha hb hab
    have hle : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
      simpa only [smul_eq_mul] using hnorm.2 hx hy ha hb hab
    exact (hg_mono.monotoneOn (norm_nonneg _) ((norm_nonneg _).trans hle) hle).trans
      (hg_conv.convexOn.2 (norm_nonneg x) (norm_nonneg y) ha hb hab)
  obtain ⟨R, _, hR⟩ := hC_bounded.exists_pos_norm_le
  have hbounds : ∀ x ∈ C, ‖x‖ ∈ Icc (0 : ℝ) R := fun x hx ↦ ⟨norm_nonneg x, hR x hx⟩
  have hpositive_gap (d : ℝ) (hd : 0 < d) :
      ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ C, ∀ y ∈ C, ‖x - y‖ = d →
        δ ≤ (g ‖x‖ + g ‖y‖) / 2 - g ‖(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y‖ := by
    let box : Set (ℝ × ℝ × ℝ) := Icc 0 R ×ˢ (Icc 0 R ×ˢ Icc 0 R)
    let radii : Set (ℝ × ℝ × ℝ) := box ∩
      ({z | z.2.2 ≤ (z.1 + z.2.1) / 2} ∩
       {z | 4 * z.2.2 ^ 2 + d ^ 2 = 2 * (z.1 ^ 2 + z.2.1 ^ 2)})
    let gap (z : ℝ × ℝ × ℝ) := (g z.1 + g z.2.1) / 2 - g z.2.2
    have hfst : Continuous (fun z : ℝ × ℝ × ℝ ↦ z.1) := continuous_fst
    have hsnd : Continuous (fun z : ℝ × ℝ × ℝ ↦ z.2.1) := continuous_fst.comp continuous_snd
    have hthird : Continuous (fun z : ℝ × ℝ × ℝ ↦ z.2.2) := continuous_snd.comp continuous_snd
    have hcompact : IsCompact radii := by
      apply (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
      exact (isClosed_le hthird ((hfst.add hsnd).div_const 2)).inter
        (isClosed_eq ((continuous_const.mul (hthird.pow 2)).add continuous_const)
          (continuous_const.mul ((hfst.pow 2).add (hsnd.pow 2))))
    have hgap_cont : ContinuousOn gap radii :=
      (((hg_cont.comp hfst.continuousOn (fun _ hz ↦ hz.1.1.1)).add
        (hg_cont.comp hsnd.continuousOn (fun _ hz ↦ hz.1.2.1.1))).div_const 2).sub
        (hg_cont.comp hthird.continuousOn (fun _ hz ↦ hz.1.2.2.1))
    have hgap_pos : ∀ z ∈ radii, 0 < gap z := by
      rintro ⟨a, b, c⟩ ⟨⟨ha, hb, hc⟩, hle, heq⟩
      change c ≤ (a + b) / 2 at hle
      change 4 * c ^ 2 + d ^ 2 = 2 * (a ^ 2 + b ^ 2) at heq
      change 0 < (g a + g b) / 2 - g c
      by_cases hab : a = b
      · subst b
        have hca : c < a := by
          by_contra! h
          have hsq : a ^ 2 ≤ c ^ 2 := by
            nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg ha.1 hc.1)]
          nlinarith [sq_pos_of_pos hd]
        have := hg_mono hc.1 ha.1 hca
        linarith
      · have hmean : (a + b) / 2 ∈ Ici (0 : ℝ) := by
          exact div_nonneg (add_nonneg ha.1 hb.1) (by norm_num)
        have hstrict := hg_conv.2 (x := a) (y := b) ha.1 hb.1 hab
          (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num)
          (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
        have hmean_eq : (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b = (a + b) / 2 := by ring
        simp only [smul_eq_mul, hmean_eq] at hstrict
        have := hg_mono.monotoneOn hc.1 hmean hle
        linarith
    have hmem (x : H) (hx : x ∈ C) (y : H) (hy : y ∈ C) (hxy : ‖x - y‖ = d) :
        (‖x‖, ‖y‖, ‖(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y‖) ∈ radii := by
      let m := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
      refine ⟨⟨hbounds x hx, hbounds y hy, hbounds m
        (hC_convex hx hy (by norm_num) (by norm_num) (by norm_num))⟩, ?_, ?_⟩
      · change ‖m‖ ≤ (‖x‖ + ‖y‖) / 2
        have h := hnorm.2 hx hy (show (0 : ℝ) ≤ 1 / 2 by norm_num)
          (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
        simp only [smul_eq_mul] at h
        change ‖m‖ ≤ _ at h
        linarith
      · change 4 * ‖m‖ ^ 2 + d ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)
        dsimp only [m]
        rw [← smul_add, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), ← hxy]
        nlinarith only [parallelogram_law_with_norm ℝ x y]
    by_cases hn : radii.Nonempty
    · obtain ⟨z, hz, hzmin⟩ := hcompact.exists_isMinOn hn hgap_cont
      exact ⟨gap z, hgap_pos z hz, fun x hx y hy hxy ↦ hzmin (hmem x hx y hy hxy)⟩
    · exact ⟨1, one_pos, fun x hx y hy hxy ↦ (hn ⟨_, hmem x hx y hy hxy⟩).elim⟩
  choose δ hδpos hδ using hpositive_gap
  let ψ (r : ℝ) := if hr : 0 < r then 2 * δ r hr else if r = 0 then 0 else 1
  have hψpos : ∀ ⦃r : ℝ⦄, r ≠ 0 → 0 < ψ r := by
    intro r hr
    by_cases hp : 0 < r
    · simpa [ψ, hp] using mul_pos (by norm_num : (0 : ℝ) < 2) (hδpos r hp)
    · simp [ψ, hp, hr]
  refine ⟨ψ, hψpos, hconv.uniformConvexOn_of_midpoint ?_ ?_⟩
  · intro r
    by_cases hr : r = 0
    · simp [ψ, hr]
    · exact (hψpos hr).le
  · intro x y hx hy
    by_cases hxy : x = y
    · subst y
      rw [← add_smul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul]
      simp [ψ]
    · have hd : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      have hgap := hδ ‖x - y‖ hd x hx y hy rfl
      simp only [ψ, dite_eq_left hd]
      linarith

section

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The pointwise maximum of two functions uniformly convex on the same set with the same
modulus is uniformly convex on that set with that modulus. -/
theorem UniformConvexOn.sup
    {Q : Set E} {φ : ℝ → ℝ} {f₁ f₂ : E → ℝ}
    (hf₁ : UniformConvexOn Q φ f₁)
    (hf₂ : UniformConvexOn Q φ f₂) :
    UniformConvexOn Q φ (f₁ ⊔ f₂) := by
  refine ⟨hf₁.1, ?_⟩
  intro x hx y hy a b ha hb hab
  change f₁ (a • x + b • y) ⊔ f₂ (a • x + b • y) ≤ _
  refine sup_le ?_ ?_
  · calc
      f₁ (a • x + b • y) ≤ a • f₁ x + b • f₁ y - a * b * φ ‖x - y‖ :=
        hf₁.2 hx hy ha hb hab
      _ ≤ a • (f₁ x ⊔ f₂ x) + b • (f₁ y ⊔ f₂ y) - a * b * φ ‖x - y‖ := by
        simp only [smul_eq_mul]
        exact sub_le_sub_right
          (add_le_add (mul_le_mul_of_nonneg_left le_sup_left ha)
            (mul_le_mul_of_nonneg_left le_sup_left hb)) _
  · calc
      f₂ (a • x + b • y) ≤ a • f₂ x + b • f₂ y - a * b * φ ‖x - y‖ :=
        hf₂.2 hx hy ha hb hab
      _ ≤ a • (f₁ x ⊔ f₂ x) + b • (f₁ y ⊔ f₂ y) - a * b * φ ‖x - y‖ := by
        simp only [smul_eq_mul]
        exact sub_le_sub_right
          (add_le_add (mul_le_mul_of_nonneg_left le_sup_right ha)
            (mul_le_mul_of_nonneg_left le_sup_right hb)) _

/-- The pointwise maximum of two strongly convex functions on the same set is strongly convex
with parameter equal to the minimum of their parameters. -/
theorem StrongConvexOn.sup
    {Q : Set E} {f₁ f₂ : E → ℝ} {μ₁ μ₂ : ℝ}
    (hf₁ : StrongConvexOn Q μ₁ f₁)
    (hf₂ : StrongConvexOn Q μ₂ f₂) :
    StrongConvexOn Q (min μ₁ μ₂) (f₁ ⊔ f₂) := by
  have hf₁' : StrongConvexOn Q (min μ₁ μ₂) f₁ := hf₁.mono (min_le_left _ _)
  have hf₂' : StrongConvexOn Q (min μ₁ μ₂) f₂ := hf₂.mono (min_le_right _ _)
  unfold StrongConvexOn at hf₁' hf₂' ⊢
  exact UniformConvexOn.sup hf₁' hf₂'

end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function admits a finite degree-`p` uniform-convexity parameter when the positive whole-space
degree-`p` uniform-convexity witnesses form a nonempty set that is bounded above in `ℝ`. The
supremum of this set is then a finite real parameter. -/
class HasUniformConvexityParameterOfDegree (p : ℕ) (f : E → ℝ) : Prop where
  /-- Existence of a positive whole-space degree-`p` uniform-convexity witness. -/
  exists_mem : ∃ σ > 0,
    UniformConvexOn Set.univ (uniformConvexPowerModulus σ (p : ℝ)) f
  /-- The positive witness set defining `σ_p(f)` is bounded above in `ℝ`. -/
  bddAbove : BddAbove
    {σ : ℝ | 0 < σ ∧ UniformConvexOn Set.univ (uniformConvexPowerModulus σ (p : ℝ)) f}

namespace HasUniformConvexityParameterOfDegree

/-- Under the finite degree-`p` uniform-convexity certificate, the set of positive
coefficients for global uniform convexity with the degree-`p` power modulus is nonempty. -/
theorem nonempty
    {p : ℕ} {f : E → ℝ}
    [hf : HasUniformConvexityParameterOfDegree p f] :
    Set.Nonempty
      {σ : ℝ | 0 < σ ∧ UniformConvexOn Set.univ (uniformConvexPowerModulus σ (p : ℝ)) f} := by
  rcases hf.exists_mem with ⟨σ, hσ, huniform⟩
  exact ⟨σ, hσ, huniform⟩

end HasUniformConvexityParameterOfDegree

/-- The canonical degree-`p` uniform-convexity parameter `σ_p(f)`, defined as the supremum of all
positive coefficients whose degree-`p` power modulus makes `f` uniformly convex on the
whole space, assuming that this witness set is nonempty and bounded above. -/
@[expose] noncomputable def uniformConvexityParameterOfDegree
    (f : E → ℝ) (p : ℕ) [HasUniformConvexityParameterOfDegree p f] : ℝ :=
  sSup
    {σ : ℝ |
      0 < σ ∧ UniformConvexOn Set.univ (uniformConvexPowerModulus σ (p : ℝ)) f}

namespace HasUniformConvexityParameterOfDegree

/-- Every positive coefficient giving global uniform convexity with the degree-`p` power
modulus is at most the degree-`p` uniform-convexity supremum. -/
theorem le_uniformConvexityParameterOfDegree
    {p : ℕ} {f : E → ℝ} [hf : HasUniformConvexityParameterOfDegree p f]
    {σ : ℝ}
    (hσ : 0 < σ)
    (huniform : UniformConvexOn Set.univ (uniformConvexPowerModulus σ (p : ℝ)) f) :
    σ ≤ uniformConvexityParameterOfDegree f p :=
  le_csSup hf.bddAbove ⟨hσ, huniform⟩

/-- The degree-`p` uniform-convexity supremum is strictly positive when the positive
witness set is nonempty and bounded above. -/
theorem uniformConvexityParameterOfDegree_pos
    {p : ℕ} {f : E → ℝ} [hf : HasUniformConvexityParameterOfDegree p f] :
    0 < uniformConvexityParameterOfDegree f p := by
  rcases hf.exists_mem with ⟨σ, hσ, huniform⟩
  exact lt_of_lt_of_le hσ <| le_uniformConvexityParameterOfDegree hσ huniform

end HasUniformConvexityParameterOfDegree

end
