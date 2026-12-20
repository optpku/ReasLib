/-
Source: https://github.com/openai/math
Integration reference: https://github.com/qinz1yang/differential-geometry
-/

/-
Adapted from the OpenAI Navier–Stokes formalization in openai/math at
adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0).
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Algebra.Field.Periodic
public import Mathlib.Topology.Order.Compact

/-!
# Derivatives and first jets of periodic functions

Differentiation preserves the period, including at points where the
derivative is defined to be zero. For a differentiable family over a
compact interval the range of the time-dependent first jet is compact
as soon as the jet is continuous on one closed period.
-/

public section

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem Function.Periodic.deriv {f : ℝ → E} {c : ℝ} (hf : Function.Periodic f c) :
    Function.Periodic (deriv f) c := by
  intro x
  rw [← deriv_comp_add_const]
  exact congrArg (fun g : ℝ → E => _root_.deriv g x) (funext hf)

theorem Function.Periodic.iteratedDeriv {f : ℝ → E} {c : ℝ} (hf : Function.Periodic f c)
    (k : ℕ) : Function.Periodic (iteratedDeriv k f) c := by
  induction k with
  | zero => exact hf
  | succ k ih => simpa only [iteratedDeriv_succ] using ih.deriv

theorem Function.Periodic.integral_deriv_eq_zero [CompleteSpace E] {f : ℝ → E} {c : ℝ}
    (hp : Function.Periodic f c) (hf : ContDiff ℝ 1 f) (a : ℝ) :
    (∫ x in a..a + c, _root_.deriv f x) = 0 := by
  obtain ⟨hd, hc⟩ := contDiff_one_iff_deriv.mp hf
  rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => hd x) (hc.intervalIntegrable _ _),
    hp a, sub_self]

theorem Function.Periodic.isCompact_image_firstJet
    {u : ℝ → ℝ → E} {s v L : ℝ} (hL : 0 < L)
    (hper : ∀ x t, u (x + L) t = u x t)
    (hu : ContinuousOn (Function.uncurry u) (Icc 0 L ×ˢ Icc s v))
    (hDu : ContinuousOn (fun p : ℝ × ℝ => _root_.deriv (fun y => u y p.2) p.1)
      (Icc 0 L ×ˢ Icc s v)) :
    IsCompact ((fun p : ℝ × ℝ => (p.2, u p.1 p.2, _root_.deriv (fun y => u y p.2) p.1)) ''
      (univ ×ˢ Icc s v)) := by
  let Φ : ℝ × ℝ → ℝ × E × E :=
    fun p => (p.2, u p.1 p.2, _root_.deriv (fun y => u y p.2) p.1)
  have hΦ : ContinuousOn Φ (Icc 0 L ×ˢ Icc s v) :=
    continuousOn_snd.prodMk (hu.prodMk hDu)
  have heq : Φ '' (univ ×ˢ Icc s v) = Φ '' (Icc 0 L ×ˢ Icc s v) := by
    apply Subset.antisymm
    · rintro _ ⟨⟨x, t⟩, hxt, rfl⟩
      have hp : Function.Periodic (fun y => Φ (y, t)) L := by
        intro y
        dsimp only [Φ]
        rw [hper, (show Function.Periodic (fun z => u z t) L from fun z => hper z t).deriv y]
      obtain ⟨y, hy, hxy⟩ := hp.exists_mem_Ico₀ hL x
      exact ⟨(y, t), ⟨⟨hy.1, hy.2.le⟩, hxt.2⟩, hxy.symm⟩
    · exact image_mono (prod_mono (subset_univ _) Subset.rfl)
  change IsCompact (Φ '' (univ ×ˢ Icc s v))
  rw [heq]
  exact (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hΦ
