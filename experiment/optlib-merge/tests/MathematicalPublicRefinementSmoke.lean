import ReasLib.Optimization.Constraints.Qualification
import ReasLib.Optimization.Optimality.KKT
import ReasLib.Optimization.Duality.Lagrangian
import ReasLib.Optimization.Algorithms.BCD.Convergence
import ReasLib.Analysis.Normed.Convergence
import Mathlib.Tactic
noncomputable section
open Set Filter Topology InnerProductSpace

-- Zero velocity is allowed in a level-set lift, including a zero-dimensional target.
example {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} {A : E →L[ℝ] F} {x : E} (hf : HasStrictFDerivAt f A x)
    (hA : A.range = ⊤) :
    ∃ γ : ℝ → E, γ 0 = x ∧ HasDerivAt γ 0 0 ∧
      ∀ᶠ t in 𝓝 0, f (γ t) = f x := by
  simpa only [map_zero,smul_zero,add_zero] using hf.exists_curve_lift hA 0

-- A feasible curve provides a tangent direction in an incomplete normed space too.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Set E} {x v : E} {γ : ℝ → E} (hd : HasDerivAt γ v 0)
    (h0 : γ 0 = x) (hF : ∀ᶠ t in 𝓝[>] 0, γ t ∈ F) :
    v ∈ posTangentConeAt F x := hd.mem_posTangentConeAt h0 hF

-- Empty constraint families leave every direction feasible on the whole space.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (x v : E) : ∃ γ : ℝ → E, γ 0 = x ∧ HasDerivAt γ v 0 ∧
      ∀ᶠ t in 𝓝[>] 0, γ t ∈ (univ : Set E) := by
  let c : Fin 0 → E → ℝ := fun i => Fin.elim0 i
  let dc : Fin 0 → E := fun i => Fin.elim0 i
  have h := exists_feasible_curve_of_linearIndependent univ c c x dc dc
    (by simp) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    (by exact linearIndependent_empty_type) v
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  simpa [c] using h

-- No inequalities: the equality multipliers are free real numbers.
example {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [Fintype ι] {f : E → ℝ} {F : Set E} {x df : E}
    (hmin : IsLocalMinOn f F x) (hd : HasGradientAt f df x)
    (c : ι → E → ℝ) (dc : ι → E) (hc : ∀ i, HasGradientAt (c i) (dc i) x)
    (hCQ : ∀ v, (∀ i, inner ℝ (dc i) v = 0) → v ∈ posTangentConeAt F x) :
    ∃ lam : ι → ℝ, HasGradientAt (fun z => f z-∑ i,lam i*c i z) 0 x := by
  let g : Fin 0 → E → ℝ := fun j => Fin.elim0 j
  let dg : Fin 0 → E := fun j => Fin.elim0 j
  obtain ⟨lam,mu,hs,_,_⟩ := hmin.exists_lagrange_multipliers_of_constraint_qualification
    hd c g dc dg hc (fun j => Fin.elim0 j) (fun v hv _ => hCQ v hv)
  exact ⟨lam,by simpa using hs⟩

-- The primal domain can be a non-vector-space type; the multiplier set is arbitrary.
example (c : ℝ) (M : Set (EuclideanSpace ℝ (Fin 0)))
    (mu : EuclideanSpace ℝ (Fin 0)) :
    IsMaxOn (lagrangian_dual_objective (univ : Set Bool) (fun _ => c) (fun _ => 0)) M mu := by
  apply isMaxOn_lagrangian_dual_objective_of_isMinOn (x:=true) (by trivial)
  · intro y _
    simp [lagrangian_apply]
  · simp
  · intro ν _
    simp

-- L=0 yields the exact coefficient1/(2t), with no artificial positive smoothness bound.
example {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {f : E → ℝ} {g : F → ℝ} {H : WithLp 2 (E × F) → ℝ} {t : ℝ}
    {z : ℕ → WithLp 2 (E × F)} (horbit : BCD.IsOrbit f g H (fun _ => t) (fun _ => t) z)
    (hH : Differentiable ℝ H) (hL : LipschitzWith 0 (gradient H)) (ht : 0 < t) :
    Antitone (BCD.objective f g H ∘ z) := by
  apply antitone_nat_of_succ_le
  intro k
  have h := horbit.descent_with_coefficient hH hL ht k
  have hn : 0 ≤ (1/t-(0:NNReal))/2*‖z (k+1)-z k‖^2 := by
    simp only [NNReal.coe_zero,sub_zero]
    positivity
  change BCD.objective f g H (z (k+1)) ≤ BCD.objective f g H (z k)
  linarith

-- Pointwise LSC suffices, without KL, properness, a small step or boundedness.
example {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {f : E → ℝ} {g : F → ℝ} {H : WithLp 2 (E × F) → ℝ} {L : NNReal} {t : ℝ}
    {z : ℕ → WithLp 2 (E × F)} (horbit : BCD.IsOrbit f g H (fun _ => t) (fun _ => t) z)
    (hH : Differentiable ℝ H) (hL : LipschitzWith L (gradient H)) (ht : 0 < t)
    {α : ℕ → ℕ} {p : WithLp 2 (E × F)} (hf : LowerSemicontinuousAt f p.fst)
    (hg : LowerSemicontinuousAt g p.snd) (hs : Tendsto (fun k => ‖z (k+1)-z k‖) atTop (𝓝 0))
    (hα : StrictMono α) (hp : Tendsto (z ∘ α) atTop (𝓝 p)) :
    Tendsto (fun n => f (z (α n)).fst+g (z (α n)).snd) atTop (𝓝 (f p.fst+g p.snd)) := by
  have h := horbit.tendsto_values_subseq hH hL ht hf hg hs hα hp
  exact h.1.add h.2.1

-- A given cluster point needs no compactness or KL hypothesis.
example {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {f : E → ℝ} {g : F → ℝ} {H : WithLp 2 (E × F) → ℝ} {L : NNReal} {t : ℝ}
    {z : ℕ → WithLp 2 (E × F)} (horbit : BCD.IsOrbit f g H (fun _ => t) (fun _ => t) z)
    (hH : Differentiable ℝ H) (hL : LipschitzWith L (gradient H)) (ht : 0 < t) (hsmall : t*L<1)
    {p : WithLp 2 (E × F)} (hf : LowerSemicontinuousAt f p.fst)
    (hg : LowerSemicontinuousAt g p.snd) (hs : Tendsto (fun k => ‖z (k+1)-z k‖) atTop (𝓝 0))
    (hp : MapClusterPt p atTop z) :
    0 ∈ innerProductLimitingSubdifferentialAt (BCD.objective f g H) p :=
  horbit.isCritical_of_mapClusterPt hH hL ht hf hg hs hp

-- Relative error also works for the normed additive groupℤ, which has no real scalar action.
example {u : ℕ → ℤ} {v : ℤ} (hne : ∀ᶠ n in atTop,u n ≠ 0)
    (h : Tendsto (fun n => ‖u n-v‖/‖u n‖) atTop (𝓝 0)) : Tendsto u atTop (𝓝 v) :=
  tendsto_of_norm_sub_div_norm_tendsto_zero hne h

-- A zero inverse-Lipschitz constant is not divided out.
example {E F : Type*} [NormedAddCommGroup E] [PseudoMetricSpace F]
    {l : Filter ℕ} {u : ℕ → E} {v : E} {f : E → F}
    (hf : AntilipschitzWith 0 f) (hne : ∀ᶠ n in l,u n ≠ 0)
    (h : Tendsto (fun n => dist (f (u n)) (f v)/‖u n‖) l (𝓝 0)) : Tendsto u l (𝓝 v) :=
  hf.tendsto_of_dist_div_norm_tendsto_zero hne h
