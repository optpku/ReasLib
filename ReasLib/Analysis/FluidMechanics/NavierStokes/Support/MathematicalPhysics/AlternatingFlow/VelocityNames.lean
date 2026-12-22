/-
Source: https://github.com/openai/math
-/

/- Adapted from openai/math, lean/OAI/MathematicalPhysics/AlternatingFlow/VelocityNames.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
import ReasLib.Analysis.FluidMechanics.NavierStokes.Support.MathematicalPhysics.AlternatingFlow.BaseNames

namespace OAI

section VelocityNamesDevelopment

open scoped BigOperators Topology ContDiff
namespace AlternatingNS.Effective
open scoped Rat.ReducedPair

variable {A : Type*} [Primcodable A]

lemma JetBound.curl_named {f : A → Space → ℝ} (hf : JetBound f)
    (hn : Named (fun z : A × RationalSpaceTimeTuple => f z.1 (rationalPoint z.2).2))
    (i j : A → Fin 3) (hi : Computable i) (hj : Computable j) :
    Named (fun z : (A × Fin 3) × RationalSpaceTimeTuple =>
      Spatial.curl (i z.1.1) (j z.1.1) (f z.1.1) (rationalPoint z.2).2 z.1.2) := by
  have hp : Computable (fun z : (A × Fin 3) × RationalSpaceTimeTuple => (z.1.1,z.2)) :=
    (Computable.fst.comp Computable.fst).pair Computable.snd
  have hdj := (hf.spatial_d_named hn j hj).comp hp
  have hdi := (hf.spatial_d_named hn i hi).comp hp
  have hqi : Computable (fun z : (A × Fin 3) × RationalSpaceTimeTuple => decide (z.1.2 = i z.1.1)) := Primrec.eq.decide.to_comp.comp (Computable.snd.comp Computable.fst)
    (hi.comp (Computable.fst.comp Computable.fst))
  have hqj : Computable (fun z : (A × Fin 3) × RationalSpaceTimeTuple => decide (z.1.2 = j z.1.1)) := Primrec.eq.decide.to_comp.comp (Computable.snd.comp Computable.fst)
    (hj.comp (Computable.fst.comp Computable.fst))
  exact ((Named.ite _ hqi hdj (Named.const 0)).sub
    (Named.ite _ hqj hdi (Named.const 0))).congr (by
      intro z; simp [Spatial.curl, Spatial.e_apply])

lemma loading_named : Named (fun z : ((Machine × List ℕ) × Fin 3) × RationalSpaceTimeTuple =>
    Construction.loading z.1.1.1 z.1.1.2 (rationalPoint z.2).2 z.1.2) := by
  exact loadPotential_bound.curl_named loadPotential_named (fun _ => 1) (fun _ => 0)
    (Computable.const 1) (Computable.const 0)

lemma slot_named : Named (fun z : (((Machine × ℕ) × ℕ) × Fin 3) × RationalSpaceTimeTuple =>
    Construction.slot z.1.1.1.1 z.1.1.1.2 z.1.1.2 (rationalPoint z.2).2 z.1.2) := by
  exact slotPotential_bound.curl_named slotPotential_named
    (fun p => Construction.receiverIndex p.2) (fun _ => 0)
    (receiver_computable.comp Computable.snd) (Computable.const 0)

lemma piece_named : Named (fun z : (((Machine × List ℕ) × ℕ) × Fin 3) × RationalSpaceTimeTuple =>
    Construction.piece z.1.1.1.1 z.1.1.1.2 z.1.1.2 (rationalPoint z.2).2 z.1.2) := by
  let P := (((Machine × List ℕ) × ℕ) × Fin 3) × RationalSpaceTimeTuple
  have hM : Computable (fun z : P => z.1.1.1.1) :=
    Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
  have hw : Computable (fun z : P => z.1.1.1.2) :=
    Computable.snd.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
  have hn : Computable (fun z : P => z.1.1.2) :=
    Computable.snd.comp (Computable.fst.comp Computable.fst)
  have hi : Computable (fun z : P => z.1.2) := Computable.snd.comp Computable.fst
  have hload := loading_named.comp (((hM.pair hw).pair hi).pair Computable.snd)
  have hslot := slot_named.comp ((((hM.pair (Computable.list_length.comp hw)).pair
    (Primrec.nat_sub.to_comp.comp hn (Computable.const 1))).pair hi).pair Computable.snd)
  exact (Named.ite (fun z : P => z.1.1.2 = 0)
    (Primrec.eq.decide.to_comp.comp hn (Computable.const 0)) hload hslot).congr
      (by rintro ⟨⟨⟨⟨M,w⟩,n⟩,i⟩,q⟩; cases n <;> rfl)

lemma clock_bound : JetBound (fun _ : Unit => OAI.transitionClock) := by
  have hclock := transition_scaled.affine (fun _ _ => zero_le_one) (fun _ _ => 2)
    (fun _ _ => -1/2) (fun _ => 2) (Computable.const 2) (by intros; norm_num)
  obtain ⟨hs,B,hB,h⟩ := hclock
  refine ⟨fun _ => OAI.transitionClock.smooth, B, hB, fun p r x => ?_⟩
  have he : (fun t => Real.smoothTransition (2 * t + -1/2)) = OAI.transitionClock := by
    funext t; unfold OAI.transitionClock; congr 1; ring
  simpa only [one_pow, mul_one, he] using h p r 0 x

lemma pulse_rational_named : Named (fun q : ℚ => Profiles.pulse (q : ℝ)) := by
  have hf := clock_bound.comp_unit (fun _ => ContinuousLinearMap.fst ℝ ℝ Space) (fun _ => norm_fst)
  have hn : Named (fun z : Unit × RationalSpaceTimeTuple => OAI.transitionClock (rationalPoint z.2).1) := by
    have ht := Named.rational (Computable.fst.comp (Computable.snd : Computable (Prod.snd : Unit × RationalSpaceTimeTuple → _)))
    exact (((Named.const 2).mul ht).sub (Named.const (1/2))).transition.congr (by
      intro z; simp [OAI.transitionClock, rationalPoint])
  have hd := hf.named_directional hn (fun _ => 0) (Computable.const 0)
  have hdc := hd.comp ((Computable.const ()).pair (Computable.id.pair
    ((Computable.const (0:ℚ)).pair ((Computable.const (0:ℚ)).pair (Computable.const (0:ℚ))))))
  apply hdc.congr
  intro q
  change fderiv ℝ (OAI.transitionClock ∘ Prod.fst) ((q:ℝ),_) (1,0) = deriv OAI.transitionClock (q:ℝ)
  rw [fderiv_comp _ (OAI.transitionClock.smooth.differentiable (by simp) _) differentiableAt_fst, fderiv_fst]
  rfl

lemma velocity_named : Named (fun z : ((Machine × List ℕ) × Fin 3) × RationalSpaceTimeTuple =>
    Construction.velocity z.1.1.1 z.1.1.2 (rationalPoint z.2).1 (rationalPoint z.2).2 z.1.2) := by
  let P := ((Machine × List ℕ) × Fin 3) × RationalSpaceTimeTuple
  have hq : Computable (fun z : P => z.2.1) := Computable.fst.comp Computable.snd
  let N : P → ℕ := fun z => z.2.1.num.natAbs+1
  have hN : Computable N := Computable.succ.comp (Primrec.int_natAbs.to_comp.comp (Primrec.rat_num.to_comp.comp hq))
  have hterm : Named (fun z : P × ℕ => Profiles.pulse ((rationalPoint z.1.2).1 - z.2) *
      Construction.piece z.1.1.1.1 z.1.1.1.2 z.2 (rationalPoint z.1.2).2 z.1.1.2) := by
    have hh := pulse_rational_named.comp (Primrec.rat_sub.to_comp.comp
      (hq.comp Computable.fst) (Primrec.rat_nat.to_comp.comp Computable.snd))
    have hp := piece_named.comp
      ((((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair Computable.snd).pair
        (Computable.snd.comp (Computable.fst.comp Computable.fst))).pair
        (Computable.snd.comp Computable.fst))
    exact (hh.mul hp).congr (by intro z; simp [rationalPoint])
  apply (hterm.sum_range N hN).congr
  intro z
  have ht : (rationalPoint z.2).1 ≤ (N z : ℝ) := by
    have hr := le_trans (le_abs_self (z.2.1 : ℝ)) (Rat.abs_cast_le_natAbs_num z.2.1)
    dsimp [N, rationalPoint]; push_cast; linarith
  rw [Construction.velocity, TimeGlue.eq_sum _ Profiles.pulse_zero_left _ _ _ (N z) ht]
  simp [WithLp.ofLp_sum, Finset.sum_apply]

end AlternatingNS.Effective

end VelocityNamesDevelopment

end OAI
