/- Adapted from the periodic and tail-space Duhamel proofs in openai/math,
revision adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
import ReasLib.Analysis.FluidMechanics.NavierStokes.VelocityDetection.TimeIntegral

/-! # Time derivative of a Duhamel integral -/

open Function MeasureTheory

namespace ReasLib

/-- Differentiating a time-translated kernel under a moving integral adds its
zero-time value at the current forcing term. -/
theorem hasDerivAt_duhamelIntegral {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K D : ℝ → X → E} {F : ℝ → X}
    (hK : Continuous (uncurry K)) (hD : Continuous (uncurry D))
    (hd : ∀ x s, HasDerivAt (fun u => K u x) (D s x) s)
    (hF : Continuous F) (a t : ℝ) :
    HasDerivAt (fun s => ∫ r in a..s, K (s - r) (F r))
      ((∫ r in a..t, D (t - r) (F r)) + K 0 (F t)) t := by
  have hc : Continuous (fun p : ℝ × ℝ => (p.1 - p.2, F p.2)) :=
    (continuous_fst.sub continuous_snd).prodMk (hF.comp continuous_snd)
  have h (s r : ℝ) : HasDerivAt (fun u => K (u - r) (F r)) (D (s - r) (F r)) s := by
    simpa only [one_smul, comp_def, id_eq] using
      (hd (F r) (s - r)).scomp s ((hasDerivAt_id s).sub_const r)
  simpa only [sub_self] using OAI.VelocityDetection.TimeIntegral.hasDerivAt_diagonal
    (K := fun s r => K (s - r) (F r)) (L := fun s r => D (s - r) (F r))
    (hK.comp hc) (hD.comp hc) h a t

end ReasLib
