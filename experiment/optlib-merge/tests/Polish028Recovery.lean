import ReasLib.Optimization.Algorithms.BCD.Convergence
import ReasLib.Optimization.Algorithms.ADMM.Convex
import Lean
import Mathlib.Tactic
noncomputable section
open Set Filter Topology InnerProductSpace
universe u_1 u_2 u_3
namespace OptlibRecovery.Polish028
theorem old_admm_potential_descent :
∀ {E₁ : Type u_1} {E₂ : Type u_2} {F : Type u_3} [inst : NormedAddCommGroup E₁] [inst_1 : InnerProductSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] [inst_3 : NormedAddCommGroup E₂] [inst_4 : InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [inst_6 : NormedAddCommGroup F] [inst_7 : InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {f₁ : E₁ → ℝ} {f₂ : E₂ → ℝ}
  {A₁ : E₁ →L[ℝ] F} {A₂ : E₂ →L[ℝ] F} {b : F} {ρ τ : ℝ} {x₁ : ℕ → E₁} {x₂ : ℕ → E₂} {y : ℕ → F},
  ADMM.IsOrbit f₁ f₂ A₁ A₂ b ρ τ x₁ x₂ y →
    ConvexOn ℝ Set.univ f₁ →
      ConvexOn ℝ Set.univ f₂ →
        0 < ρ →
          0 < τ ∧ τ < (1 + √5) / 2 →
            ∀ (a₁ : E₁) (a₂ : E₂) (ell : F),
              ADMM.IsKKT f₁ f₂ A₁ A₂ b a₁ a₂ ((InnerProductSpace.toDualMap ℝ F) ell) →
                ∀ (n : ℕ+),
                  ADMM.potential A₁ A₂ ρ τ a₁ a₂ ell (x₁ ↑n) (x₂ ↑n) (y ↑n) -
                      ADMM.potential A₁ A₂ ρ τ a₁ a₂ ell (x₁ (↑n + 1)) (x₂ (↑n + 1)) (y (↑n + 1)) ≥
                    min τ (1 + τ - τ ^ 2) * ρ * ‖A₂ (x₂ ↑n - x₂ (↑n + 1))‖ ^ 2 +
                      min 1 (1 + 1 / τ - τ) * ρ * ‖A₁ (x₁ (↑n + 1) - a₁) + A₂ (x₂ (↑n + 1) - a₂)‖ ^ 2 := by
  intros E₁ E₂ F _ _ _ _ _ _ _ _ _ f₁ f₂ A₁ A₂ b ρ τ x₁ x₂ y h hf₁ hf₂ hρ hτ
  exact h.potential_descent hf₁ hf₂ hρ hτ

theorem old_admm_summable_residual_sq :
∀ {E₁ : Type u_1} {E₂ : Type u_2} {F : Type u_3} [inst : NormedAddCommGroup E₁] [inst_1 : InnerProductSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] [inst_3 : NormedAddCommGroup E₂] [inst_4 : InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [inst_6 : NormedAddCommGroup F] [inst_7 : InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {f₁ : E₁ → ℝ} {f₂ : E₂ → ℝ}
  {A₁ : E₁ →L[ℝ] F} {A₂ : E₂ →L[ℝ] F} {b : F} {ρ τ : ℝ} {x₁ : ℕ → E₁} {x₂ : ℕ → E₂} {y : ℕ → F},
  ADMM.IsOrbit f₁ f₂ A₁ A₂ b ρ τ x₁ x₂ y →
    ConvexOn ℝ Set.univ f₁ →
      ConvexOn ℝ Set.univ f₂ →
        0 < ρ →
          0 < τ ∧ τ < (1 + √5) / 2 →
            (∃ a₁ a₂ ell, ADMM.IsKKT f₁ f₂ A₁ A₂ b a₁ a₂ ((InnerProductSpace.toDualMap ℝ F) ell)) →
              Summable fun n => ‖A₁ (x₁ n) + A₂ (x₂ n) - b‖ ^ 2 := by
  intros E₁ E₂ F _ _ _ _ _ _ _ _ _ f₁ f₂ A₁ A₂ b ρ τ x₁ x₂ y h hf₁ hf₂ hρ hτ
  exact h.summable_residual_sq hf₁ hf₂ hρ hτ

theorem old_admm_summable_second_image_step_sq :
∀ {E₁ : Type u_1} {E₂ : Type u_2} {F : Type u_3} [inst : NormedAddCommGroup E₁] [inst_1 : InnerProductSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] [inst_3 : NormedAddCommGroup E₂] [inst_4 : InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [inst_6 : NormedAddCommGroup F] [inst_7 : InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {f₁ : E₁ → ℝ} {f₂ : E₂ → ℝ}
  {A₁ : E₁ →L[ℝ] F} {A₂ : E₂ →L[ℝ] F} {b : F} {ρ τ : ℝ} {x₁ : ℕ → E₁} {x₂ : ℕ → E₂} {y : ℕ → F},
  ADMM.IsOrbit f₁ f₂ A₁ A₂ b ρ τ x₁ x₂ y →
    ConvexOn ℝ Set.univ f₁ →
      ConvexOn ℝ Set.univ f₂ →
        0 < ρ →
          0 < τ ∧ τ < (1 + √5) / 2 →
            (∃ a₁ a₂ ell, ADMM.IsKKT f₁ f₂ A₁ A₂ b a₁ a₂ ((InnerProductSpace.toDualMap ℝ F) ell)) →
              Summable fun n => ‖A₂ (x₂ (n + 1) - x₂ n)‖ ^ 2 := by
  intros E₁ E₂ F _ _ _ _ _ _ _ _ _ f₁ f₂ A₁ A₂ b ρ τ x₁ x₂ y h hf₁ hf₂ hρ hτ
  exact h.summable_second_image_step_sq hf₁ hf₂ hρ hτ

theorem old_bcd_summable_step_squares :
∀ {E : Type u_1} {F : Type u_2} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E]
  [inst_2 : CompleteSpace E] [inst_3 : NormedAddCommGroup F] [inst_4 : InnerProductSpace ℝ F] [inst_5 : CompleteSpace F]
  {f : E → ℝ} {g : F → ℝ} {H : WithLp 2 (E × F) → ℝ} {L : NNReal} {t : ℝ} {z : ℕ → WithLp 2 (E × F)},
  BCD.IsOrbit f g H (fun x => t) (fun x => t) z →
    Differentiable ℝ H →
      LipschitzWith L (gradient H) →
        0 < t → t * ↑L < 1 → BddBelow (Set.range (BCD.objective f g H)) → Summable fun k => ‖z (k + 1) - z k‖ ^ 2 := by
  intros E F _ _ _ _ _ _ f g H L t z ho hH hLip ht hstep hlower
  apply ho.summable_step_squares hH hLip ht hstep
  apply hlower.mono
  rintro _ ⟨n,rfl⟩
  exact mem_range_self (z n)

theorem old_bcd_summable_steps :
∀ {E : Type u_1} {F : Type u_2} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E]
  [inst_2 : CompleteSpace E] [inst_3 : NormedAddCommGroup F] [inst_4 : InnerProductSpace ℝ F] [inst_5 : CompleteSpace F]
  {f : E → ℝ} {g : F → ℝ} {H : WithLp 2 (E × F) → ℝ} {L : NNReal} {t : ℝ} {z : ℕ → WithLp 2 (E × F)} [ProperSpace E]
  [ProperSpace F],
  BCD.IsOrbit f g H (fun x => t) (fun x => t) z →
    LowerSemicontinuous f →
      LowerSemicontinuous g →
        Differentiable ℝ H →
          LipschitzWith L (gradient H) →
            0 < t →
              t * ↑L < 1 →
                Bornology.IsBounded (Set.range z) →
                  (∀ (p : WithLp 2 (E × F)),
                      innerProductLimitingSubdifferentialAt (BCD.objective f g H) p ≠ ∅ →
                        HasKLAt (BCD.objective f g H)
                          (fun q => Metric.infEDist 0 (innerProductLimitingSubdifferentialAt (BCD.objective f g H) q))
                          p) →
                    BddBelow (Set.range (BCD.objective f g H)) → Summable fun k => ‖z (k + 1) - z k‖ := by
  intros E F _ _ _ _ _ _ f g H L t z _ _ ho hf hg hH hLip ht hstep hb hKL hlower
  letI : ProperSpace (WithLp 2 (E × F)) :=
    (WithLp.prod_antilipschitzWith_toLp 2 E F).properSpace
      (WithLp.prod_continuous_toLp 2 E F) (WithLp.toLp_surjective 2)
  have hlo : BddBelow (range (fun n => BCD.objective f g H (z n))) := by
    apply hlower.mono
    rintro _ ⟨n,rfl⟩
    exact mem_range_self (z n)
  have hv : Tendsto (fun k => ‖z (k+1)-z k‖) atTop (𝓝 0) := by
    simpa using (ho.summable_step_squares hH hLip ht hstep hlo).tendsto_atTop_zero.sqrt
  have hkc (p : WithLp 2 (E × F)) (hp : MapClusterPt p atTop z) :
      HasKLAt (BCD.objective f g H)
        (fun q => Metric.infEDist 0 (innerProductLimitingSubdifferentialAt (BCD.objective f g H) q)) p := by
    apply hKL p
    intro he
    have hc := ho.isCritical_of_mapClusterPt hH hLip ht (hf p.fst) (hg p.snd) hv hp
    simp only [he,mem_empty_iff_false] at hc
  exact ho.summable_steps (fun p _ => hf p.fst) (fun p _ => hg p.snd) hH hLip ht hstep
    hb.isCompact_closure hkc hlo

theorem old_bcd_tendsto_critical :
∀ {E : Type u_1} {F : Type u_2} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E]
  [inst_2 : CompleteSpace E] [inst_3 : NormedAddCommGroup F] [inst_4 : InnerProductSpace ℝ F] [inst_5 : CompleteSpace F]
  {f : E → ℝ} {g : F → ℝ} {H : WithLp 2 (E × F) → ℝ} {L : NNReal} {t : ℝ} {z : ℕ → WithLp 2 (E × F)} [ProperSpace E]
  [ProperSpace F],
  BCD.IsOrbit f g H (fun x => t) (fun x => t) z →
    LowerSemicontinuous f →
      LowerSemicontinuous g →
        Differentiable ℝ H →
          LipschitzWith L (gradient H) →
            0 < t →
              t * ↑L < 1 →
                Bornology.IsBounded (Set.range z) →
                  (∀ (p : WithLp 2 (E × F)),
                      innerProductLimitingSubdifferentialAt (BCD.objective f g H) p ≠ ∅ →
                        HasKLAt (BCD.objective f g H)
                          (fun q => Metric.infEDist 0 (innerProductLimitingSubdifferentialAt (BCD.objective f g H) q))
                          p) →
                    BddBelow (Set.range (BCD.objective f g H)) →
                      ∃ p,
                        Filter.Tendsto z Filter.atTop (nhds p) ∧
                          0 ∈ innerProductLimitingSubdifferentialAt (BCD.objective f g H) p := by
  intros E F _ _ _ _ _ _ f g H L t z _ _ ho hf hg hH hLip ht hstep hb hKL hlower
  letI : ProperSpace (WithLp 2 (E × F)) :=
    (WithLp.prod_antilipschitzWith_toLp 2 E F).properSpace
      (WithLp.prod_continuous_toLp 2 E F) (WithLp.toLp_surjective 2)
  have hlo : BddBelow (range (fun n => BCD.objective f g H (z n))) := by
    apply hlower.mono
    rintro _ ⟨n,rfl⟩
    exact mem_range_self (z n)
  have hv : Tendsto (fun k => ‖z (k+1)-z k‖) atTop (𝓝 0) := by
    simpa using (ho.summable_step_squares hH hLip ht hstep hlo).tendsto_atTop_zero.sqrt
  have hkc (p : WithLp 2 (E × F)) (hp : MapClusterPt p atTop z) :
      HasKLAt (BCD.objective f g H)
        (fun q => Metric.infEDist 0 (innerProductLimitingSubdifferentialAt (BCD.objective f g H) q)) p := by
    apply hKL p
    intro he
    have hc := ho.isCritical_of_mapClusterPt hH hLip ht (hf p.fst) (hg p.snd) hv hp
    simp only [he,mem_empty_iff_false] at hc
  exact ho.tendsto_critical (fun p _ => hf p.fst) (fun p _ => hg p.snd) hH hLip ht hstep
    hb.isCompact_closure hkc hlo

end OptlibRecovery.Polish028
open Lean Elab Command Meta
run_cmd liftTermElabM do
  let mut entries : Array Json := #[]
  do
    let ci ← getConstInfo ``OptlibRecovery.Polish028.old_admm_potential_descent
    let axs ← collectAxioms ``OptlibRecovery.Polish028.old_admm_potential_descent
    entries := entries.push (Json.mkObj [("source_name",toJson "ADMM.IsOrbit.potential_descent"),
      ("type_expr",toJson (reprStr ci.type)),("axioms",toJson (axs.map Name.toString))])
  do
    let ci ← getConstInfo ``OptlibRecovery.Polish028.old_admm_summable_residual_sq
    let axs ← collectAxioms ``OptlibRecovery.Polish028.old_admm_summable_residual_sq
    entries := entries.push (Json.mkObj [("source_name",toJson "ADMM.IsOrbit.summable_residual_sq"),
      ("type_expr",toJson (reprStr ci.type)),("axioms",toJson (axs.map Name.toString))])
  do
    let ci ← getConstInfo ``OptlibRecovery.Polish028.old_admm_summable_second_image_step_sq
    let axs ← collectAxioms ``OptlibRecovery.Polish028.old_admm_summable_second_image_step_sq
    entries := entries.push (Json.mkObj [("source_name",toJson "ADMM.IsOrbit.summable_second_image_step_sq"),
      ("type_expr",toJson (reprStr ci.type)),("axioms",toJson (axs.map Name.toString))])
  do
    let ci ← getConstInfo ``OptlibRecovery.Polish028.old_bcd_summable_step_squares
    let axs ← collectAxioms ``OptlibRecovery.Polish028.old_bcd_summable_step_squares
    entries := entries.push (Json.mkObj [("source_name",toJson "BCD.IsOrbit.summable_step_squares"),
      ("type_expr",toJson (reprStr ci.type)),("axioms",toJson (axs.map Name.toString))])
  do
    let ci ← getConstInfo ``OptlibRecovery.Polish028.old_bcd_summable_steps
    let axs ← collectAxioms ``OptlibRecovery.Polish028.old_bcd_summable_steps
    entries := entries.push (Json.mkObj [("source_name",toJson "BCD.IsOrbit.summable_steps"),
      ("type_expr",toJson (reprStr ci.type)),("axioms",toJson (axs.map Name.toString))])
  do
    let ci ← getConstInfo ``OptlibRecovery.Polish028.old_bcd_tendsto_critical
    let axs ← collectAxioms ``OptlibRecovery.Polish028.old_bcd_tendsto_critical
    entries := entries.push (Json.mkObj [("source_name",toJson "BCD.IsOrbit.tendsto_critical"),
      ("type_expr",toJson (reprStr ci.type)),("axioms",toJson (axs.map Name.toString))])
  IO.FS.writeFile "experiment/optlib-merge/runtime/polish-028/old-type-recoveries.json" (toJson entries).pretty
