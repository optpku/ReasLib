/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Analysis.LaplaceTransform.Contour
import ReasLib.Analysis.Complex.RectangularContour.PartialFractions

/-!
# Laplace pairings against a regularised series of poles

Only the values of the multiplier on two exterior lines are required.
Each pole is shifted separately. The sum of the resulting residues is
absolute, even if several indices represent the same point.
-/

noncomputable section

open Complex Filter Asymptotics MeasureTheory Topology Set

namespace LaplaceTransform.SmoothStrip

variable {φ : ℝ → ℂ} {l u a b : ℝ}

private theorem jump (h : SmoothStrip φ l u 2)
    (ha : -a ∈ Ioo l u) (hb : -b ∈ Ioo l u)
    {p : ℂ} (hp : p.re ∈ Ioo a b) :
    VerticalIntegral' (fun s ↦ (1/(s-p) + 1/p) * bilateral φ (-s)) b -
      VerticalIntegral' (fun s ↦ (1/(s-p) + 1/p) * bilateral φ (-s)) a = bilateral φ (-p) := by
  let G := fun _ : ℂ ↦ 1/p
  let F := fun s ↦ G s + 1/(s-p)
  have hG : G =O[atImInfty (Icc a b)] fun s ↦ (1 + ‖s.im‖) ^ (0 : ℝ) :=
    IsBigO.of_bound ‖1/p‖ (Eventually.of_forall fun _ ↦ by simp [G])
  have hF : F =O[atImInfty (Icc a b)] fun s ↦ (1 + ‖s.im‖) ^ (0 : ℝ) :=
    hG.add ((isBigO_div_sub_atImInfty 1 p _).trans (isBigO_one_atImInfty _ le_rfl))
  have hi (σ : ℝ) (hσ : -σ ∈ Ioo l u) (hm : σ ∈ Icc a b) (hne : σ ≠ p.re) :
      Tendsto (pairing F φ σ) atTop (𝓝
        (VerticalIntegral' (fun s ↦ F s * bilateral φ (-s)) σ)) := by
    apply tendsto_pairing
    refine (h.isBigO_mul_bilateral ha hb hF).integrable_vertical_of_rpow hm
      (Continuous.mul ?_ (h.continuous_vertical_neg hσ)) (by norm_num)
    have hd (t : ℝ) : (σ : ℂ) + t * I - p ≠ 0 :=
      sub_ne_zero.mpr fun e ↦ hne (by simpa using congrArg re e)
    exact continuous_const.add (continuous_const.div (by fun_prop) hd)
  have hab := hp.1.le.trans hp.2.le
  have hr := h.tendsto_pairing_sub_of_simple_pole ha hb hp 1
    (fun _ _ ↦ analyticAt_const) hG le_rfl (by norm_num)
  have he := tendsto_nhds_unique
    ((hi b hb ⟨hab,le_rfl⟩ hp.2.ne').sub (hi a ha ⟨le_rfl,hab⟩ hp.1.ne)) hr
  simpa only [F, G, one_mul, add_comm (1/p)] using he

/-- A residue expansion under a summable inverse power condition.
The condition holds for the zero divisor of an entire function of order at most one. -/
theorem pairing_partialFractions {ι : Type*} [Countable ι] {c p : ι → ℂ} {F : ℂ → ℂ} {q ε : ℝ}
    (h : SmoothStrip φ l u 2) (ha : -a ∈ Ioo l u) (hb : -b ∈ Ioo l u)
    (hp : ∀ i, p i ≠ 0) (hq : q ∈ Ioo 1 2)
    (hs : Summable (fun i ↦ ‖c i‖ * ‖p i‖⁻¹ ^ q))
    (hε : 0 < ε) (hsep : ∀ i, (p i).re ∈ Icc (a+ε) (b-ε))
    (hF : ∀ s : ℂ, s.re = a ∨ s.re = b → HasSum
      (fun i ↦ c i * (1/(s-p i) + 1/p i)) (F s)) :
    Summable (fun i ↦ c i * bilateral φ (-p i)) ∧
    Tendsto (fun T ↦ pairing F φ b T - pairing F φ a T) atTop
      (𝓝 (∑' i, c i * bilateral φ (-p i))) := by
  let L := fun σ ↦ VerticalIntegral' (fun s ↦ F s * bilateral φ (-s)) σ
  let J := fun σ i ↦ c i * VerticalIntegral'
    (fun s ↦ (1/(s-p i) + 1/p i) * bilateral φ (-s)) σ
  have he (σ : ℝ) (hσ : -σ ∈ Ioo l u) (hσ' : σ = a ∨ σ = b) :
      HasSum (J σ) (L σ) ∧ Tendsto (pairing F φ σ) atTop (𝓝 (L σ)) := by
    obtain ⟨C,hC,hb⟩ := h.exists_norm_le_div_pow hσ hσ
    have hd (i : ι) : ε ≤ |σ - (p i).re| := by
      rcases hσ' with rfl | rfl
      · exact le_trans (by linarith [(hsep i).1]) (neg_le_abs _)
      · exact le_trans (by linarith [(hsep i).2]) (le_abs_self _)
    obtain ⟨hi,hj⟩ := hasSum_verticalIntegral_partialFractions (w := fun s ↦ bilateral φ (-s))
      (F := F) hq hp hs hε hd (fun s h ↦ hF s (h.symm ▸ hσ'))
      (h.continuous_vertical_neg hσ) hC fun s h ↦ by
        simpa only [norm_neg, add_comm ‖s‖] using hb (-s) (by simp [h])
    exact ⟨hj, tendsto_pairing hi⟩
  obtain ⟨hl,hl'⟩ := he a ha (Or.inl rfl)
  obtain ⟨hr,hr'⟩ := he b hb (Or.inr rfl)
  have hsum : HasSum (fun i ↦ c i * bilateral φ (-p i)) (L b - L a) := by
    refine (hr.sub hl).congr_fun fun i ↦ ?_
    have hpi : (p i).re ∈ Ioo a b :=
      ⟨by linarith [(hsep i).1], by linarith [(hsep i).2]⟩
    simp only [J, ← mul_sub, h.jump ha hb hpi]
  rw [hsum.tsum_eq]
  exact ⟨hsum.summable, hr'.sub hl'⟩

end LaplaceTransform.SmoothStrip
