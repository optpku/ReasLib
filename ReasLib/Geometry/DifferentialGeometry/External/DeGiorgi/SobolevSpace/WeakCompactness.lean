/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Analysis.Convex.WeakCompactness
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.SobolevSpace.Witnesses
import ReasLib.MeasureTheory.Function.LpSeminorm.Power
import ReasLib.MeasureTheory.Function.LpSpace.Nemytskii

/-!
# Closedness of the weak gradient and lower semicontinuity of energy

In the Hilbert case we need strong convergence only for the functions. Weak
compactness and convexity of the gradient graph then give a witness at the limit
with the limiting energy bound. In particular no formula for the limit of the
regularized gradients is required.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace DeGiorgi

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "μ" => volume.restrict Ω

theorem HasWeakGrad.congr_ae {G G' : E → E} {f f' : E → ℝ}
    (h : HasWeakGrad G f Ω) (hf : f =ᵐ[μ] f') (hg : G =ᵐ[μ] G') :
    HasWeakGrad G' f' Ω :=
  fun i => (h i).congr_ae hf (hg.mono fun _ hx => congrArg (· i) hx)

section Graph

variable {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]

/-- The distributional gradient defines a closed relation on Lᵖ. -/
theorem isClosed_setOf_hasWeakGrad :
    IsClosed {z : Lp ℝ p μ × Lp E p μ | HasWeakGrad z.2 z.1 Ω} := by
  apply IsSeqClosed.isClosed
  intro w z hw ht
  exact (MemW1pWitness.of_tendstoInLp
    (((continuous_fst.tendsto z).comp ht).tendstoInLp) (((continuous_snd.tendsto z).comp ht).tendstoInLp) hw).isWeakGrad

/-- The gradient graph is convex even when the domain is not open. -/
theorem convex_setOf_hasWeakGrad :
    Convex ℝ {z : Lp ℝ p μ × Lp E p μ | HasWeakGrad z.2 z.1 Ω} := by
  intro u hu v hv a b _ _ _
  let w (z : Lp ℝ p μ × Lp E p μ) (hz : HasWeakGrad z.2 z.1 Ω) :
      MemW1pWitness p z.1 Ω :=
    ⟨Lp.memLp _, z.2, (Lp.memLp z.2).eval_piLp, hz⟩
  let h := ((w u hu).const_smul a).add_of_one_le hp.out ((w v hv).const_smul b)
  change HasWeakGrad ⇑(a • u.2 + b • v.2) ⇑(a • u.1 + b • v.1) Ω
  refine h.isWeakGrad.congr_ae ?_ ?_
  · filter_upwards [Lp.coeFn_add (a • u.1) (b • v.1), Lp.coeFn_smul a u.1,
      Lp.coeFn_smul b v.1] with x h₁ h₂ h₃
    rw [h₁, Pi.add_apply, h₂, h₃]
    rfl
  · filter_upwards [Lp.coeFn_add (a • u.2) (b • v.2), Lp.coeFn_smul a u.2,
      Lp.coeFn_smul b v.2] with x h₁ h₂ h₃
    rw [h₁, Pi.add_apply, h₂, h₃]
    rfl

end Graph

/-- The distributional gradient energy does not depend on a choice of witness. -/
theorem MemW1pWitness.integral_weakGrad_sq_eq (hΩ : IsOpen Ω)
    {f : E → ℝ} (w v : MemW1pWitness 2 f Ω) :
    (∫ x in Ω, ‖w.weakGrad x‖ ^ 2) = ∫ x in Ω, ‖v.weakGrad x‖ ^ 2 := by
  apply integral_congr_ae
  filter_upwards [w.weakGrad_ae_eq_of_one_le hΩ (by norm_num) (by norm_num) v] with x hx
  rw [hx]

/-- Lower semicontinuity of the Dirichlet integral along a strongly convergent
sequence with converging energy majorants. -/
theorem exists_memW1pWitness_of_tendstoInLp_of_energy_le
    {u : ℕ → E → ℝ} {v : E → ℝ} {a : ℕ → ℝ} {b : ℝ}
    (hu : TendstoInLp 2 μ u v) (hb : Tendsto a atTop (𝓝 b))
    (hw : ∀ n, ∃ w : MemW1pWitness 2 (u n) Ω, ∫ x in Ω, ‖w.weakGrad x‖ ^ 2 ≤ a n) :
    ∃ w : MemW1pWitness 2 v Ω, ∫ x in Ω, ‖w.weakGrad x‖ ^ 2 ≤ b := by
  choose w hle using hw
  let G := fun n => (w n).weakGrad_memLp.toLp (w n).weakGrad
  have hG : ∀ n, HasWeakGrad (G n) ((hu.memLpSeq n).toLp (u n)) Ω := fun n =>
    (w n).isWeakGrad.congr_ae (hu.memLpSeq n).coeFn_toLp.symm
      (w n).weakGrad_memLp.coeFn_toLp.symm
  have hb₀ : 0 ≤ b := ge_of_tendsto hb (Eventually.of_forall fun n =>
    (integral_nonneg fun _ => sq_nonneg _).trans (hle n))
  have hnorm : ∀ n, ‖G n‖ ≤ Real.sqrt (a n) := by
    intro n
    apply Real.le_sqrt_of_sq_le
    rw [show ‖G n‖ = _ from Lp.norm_toLp _ (w n).weakGrad_memLp,
      ← (w n).weakGrad_memLp.integral_norm_sq_eq_eLpNorm_toReal_sq]
    exact hle n
  obtain ⟨g, hg, hgb⟩ := (convex_setOf_hasWeakGrad (p := 2) (Ω := Ω)).exists_snd_of_tendsto_of_norm_le
    isClosed_setOf_hasWeakGrad (y := G) hG hu.tendsto_toLp hb.sqrt hnorm
  have hweak : HasWeakGrad g (hu.memLp.toLp v) Ω := hg
  refine ⟨⟨hu.memLp, g, (Lp.memLp g).eval_piLp, hweak.congr_ae hu.memLp.coeFn_toLp
    EventuallyEq.rfl⟩, ?_⟩
  change (∫ x in Ω, ‖g x‖ ^ 2) ≤ b
  rw [(Lp.memLp g).integral_norm_sq_eq_eLpNorm_toReal_sq, ← Lp.norm_def]
  exact (pow_le_pow_left₀ (norm_nonneg _) hgb 2).trans_eq (Real.sq_sqrt hb₀)

/-- Remove a regularization from a power-weighted energy bound. The exponent may
be negative on a positive base. The same majorant controls both the functions
in L² and the right hand sides in L¹. -/
theorem exists_memW1pWitness_of_energy_le_add_rpow [IsFiniteMeasure (volume.restrict Ω)]
    {u f : E → ℝ} {q K : ℝ} {ε : ℕ → ℝ} {v : ℕ → E → ℝ}
    (he : ∀ n, ε n ∈ Set.Icc (0 : ℝ) 1) (he₀ : Tendsto ε atTop (𝓝 0))
    (hu : AEStronglyMeasurable u μ) (hi : IntegrableOn (fun x => u x ^ q) Ω)
    (hp : ∀ᵐ x ∂μ, 0 ≤ u x ∧ (0 < u x ∨ 0 ≤ q))
    (hle : ∀ n, ∀ᵐ x ∂μ, v n x ^ 2 ≤ (ε n + u x) ^ q)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => v n x) atTop (𝓝 (f x)))
    (hw : ∀ n, IntegrableOn (fun x => (ε n + u x) ^ q) Ω →
      ∃ w : MemW1pWitness 2 (v n) Ω,
        (∫ x in Ω, ‖w.weakGrad x‖ ^ 2) ≤ K * ∫ x in Ω, (ε n + u x) ^ q) :
    ∃ w : MemW1pWitness 2 f Ω, (∫ x in Ω, ‖w.weakGrad x‖ ^ 2) ≤ K * ∫ x in Ω, u x ^ q := by
  obtain ⟨D, hD, hdom⟩ := Integrable.exists_bound_add_rpow hi hp
  let F := fun n x => (ε n + u x) ^ q
  have hm (n : ℕ) : AEStronglyMeasurable (F n) μ :=
    ((aemeasurable_const.add hu.aemeasurable).pow_const q).aestronglyMeasurable
  have hd (n : ℕ) : ∀ᵐ x ∂μ, ‖F n x‖ ≤ D x := by
    filter_upwards [hdom, hp] with x hx hx'
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (add_nonneg (he n).1 hx'.1) q)]
    exact hx _ (he n)
  have hw' := fun n => hw n (hD.mono' (hm n) (hd n))
  have hi' : Tendsto (fun n => ∫ x in Ω, F n x) atTop (𝓝 (∫ x in Ω, u x ^ q)) := by
    refine tendsto_integral_of_dominated_convergence D hm hD hd ?_
    filter_upwards [hp] with x hx
    have he' : Tendsto (fun n => ε n + u x) atTop (𝓝 (0 + u x)) :=
      he₀.add tendsto_const_nhds
    rw [zero_add] at he'
    exact he'.rpow_const (hx.2.imp_left fun h => h.ne')
  refine exists_memW1pWitness_of_tendstoInLp_of_energy_le ?_ (hi'.const_mul K) hw'
  refine hD.tendstoInLp_two_of_sq_le (fun n => (hw' n).choose.memLp.aestronglyMeasurable)
    (fun n => ?_) ht
  filter_upwards [hle n, hdom] with x hx hd'
  rw [Real.norm_eq_abs, sq_abs]
  exact hx.trans (hd' _ (he n))

end DeGiorgi
