import ReasLib.Optimization.Algorithms.ProximalGradient.ExtendedReal
import Mathlib.Tactic
noncomputable section
open Set Filter Topology InnerProductSpace
namespace OptlibRecovery.ERealTransport
example {ι X : Type*} [NormedAddCommGroup X] {l : Filter ι} {F : X → EReal}
    {x a : ι → X} {t : ι → ℝ} {p : X} {M : ℝ}
    (hF : LowerSemicontinuousAt F p) (hfinite : ∃ r : ℝ, F p = (r:EReal))
    (hx : Tendsto x l (𝓝 p)) (ht : ∀ᶠ n in l, 0 < t n)
    (ha : ∀ᶠ n in l, ‖p-a n‖ ≤ M*t n)
    (hp : ∀ᶠ n in l, x n ∈ prox[fun u => (t n:EReal)*F u] (a n)) :
    Tendsto (fun n => F (x n)) l (𝓝 (F p)) :=
  tendsto_value_of_eventually_mem_prox_ereal hF hfinite hx ht ha hp
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
-- No step upper bound: t(n)=n+1 is unbounded.
theorem growing_steps_weakStar_critical {f : E → ℝ} {g : E → EReal}
    {L : NNReal} {z : ℕ → E} {p : E} (hf : is_l_smooth_on f univ L)
    (hz : Tendsto z atTop (𝓝 p)) (hg : LowerSemicontinuousAt g p)
    (hfinite : ∃ r : ℝ, g p = (r:EReal))
    (hp : ∀ (n : ℕ), z (n+1) ∈ prox[fun u => (((n:ℝ)+1):EReal)*g u]
      (z n-((n:ℝ)+1) • gradient f (z n))) :
    (0 : StrongDual ℝ E) ∈ weakStarLimitingSubdifferential (fun u => g u+(f u:EReal)) p :=
  strongLimitingSubdifferential_subset_weakStarLimitingSubdifferential _ _
    (hf.proximal_gradient_critical_of_tendsto_ereal (m := 1) zero_lt_one
      (fun n => by linarith [Nat.cast_nonneg (α := ℝ) n]) hz hg hfinite hp)
-- Closed nonconvex constraints; convergence stays an explicit premise.
theorem projected_orbit_limit_critical {f : E → ℝ} {C : Set E} {L : NNReal}
    {z : ℕ → E} {t : ℕ → ℝ} {p : E} {m : ℝ}
    (hf : is_l_smooth_on f univ L) (hC : IsClosed C) (hm : 0 < m)
    (ht : ∀ n, m ≤ t n) (hz : Tendsto z atTop (𝓝 p))
    (hp : ∀ n, z (n+1) ∈ P[C] (z n-t n • gradient f (z n))) :
    (0 : StrongDual ℝ E) ∈ strongLimitingSubdifferential
      (fun u => extendedIndicator C u+(f u:EReal)) p := by
  have hzn : Tendsto (fun n => z (n+1)) atTop (𝓝 p) := (tendsto_add_atTop_iff_nat 1).mpr hz
  have hpC : p ∈ C := hC.mem_of_tendsto hzn
    (Eventually.of_forall (fun n => (mem_projection_mapping_iff.mp (hp n)).1))
  apply hf.proximal_gradient_critical_of_tendsto_ereal hm ht hz
    (hC.lowerSemicontinuous_extendedIndicator p) ⟨0,by simpa using extendedIndicator_of_mem hpC⟩
  intro n
  have htn := lt_of_lt_of_le hm (ht n)
  have he : (fun u => (t n:EReal)*extendedIndicator C u) = extendedIndicator C := by
    funext u
    by_cases hu : u ∈ C
    · simp [extendedIndicator_of_mem hu]
    · simp [extendedIndicator_of_not_mem hu,EReal.mul_top_of_pos (EReal.coe_pos.mpr htn)]
  rw [he,prox_extendedIndicator_eq_projection_mapping C ⟨p,hpC⟩]
  exact hp n

-- A concrete nonvacuous case: a linear objective constrained to a singleton.
-- Steps grow without bound and the gradient centres are -(n+1), while the orbit is zero.
example : (0 : StrongDual ℝ ℝ) ∈ strongLimitingSubdifferential
    (fun u : ℝ => extendedIndicator ({0}:Set ℝ) u+(u:EReal)) 0 := by
  have hf : is_l_smooth_on (fun x : ℝ => x) univ 0 := by
    rw [is_l_smooth_on_iff]
    refine ⟨fun x _ => differentiableAt_id,?_⟩
    intro x _ y _
    simp
  apply projected_orbit_limit_critical (z := fun _ => (0:ℝ))
    (t := fun n => (n:ℝ)+1) (m := 1) hf isClosed_singleton zero_lt_one
    (fun n => by linarith [Nat.cast_nonneg (α := ℝ) n]) tendsto_const_nhds
  intro n
  rw [mem_projection_mapping_iff]
  refine ⟨by simp,?_⟩
  rw [isMinOn_iff]
  intro y hy
  have hy0 : y = 0 := by simpa only [mem_singleton_iff] using hy
  subst y
  exact le_rfl
end OptlibRecovery.ERealTransport
