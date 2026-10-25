import ReasLib.Analysis.Calculus.NormalCone
import ReasLib.Analysis.Calculus.Subdifferential.Limiting.Smooth
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic
noncomputable section
open Set Filter Topology
namespace OptlibRecovery.SubdifferentialCalculus

-- No completeness, finite dimension or inner product is available here.
section Normed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : E → EReal} {g : E → ℝ} {D : E → StrongDual ℝ E}
variable {x : E} {p : StrongDual ℝ E}

-- The field need only be differentiable near the chosen base point.
example (hg : ∀ᶠ y in 𝓝 x, HasFDerivAt g (D y) y)
    (hD : ContinuousAt D x) :
    p ∈ strongLimitingSubdifferential (fun y => F y+(g y:EReal)) x ↔
      p-D x ∈ strongLimitingSubdifferential F x :=
  mem_strongLimitingSubdifferential_add_real_iff hg hD

-- Weak-star continuity suffices on this side; no norm-continuity premise.
example (hg : ∀ᶠ y in 𝓝 x, HasFDerivAt g (D y) y)
    (hD : ContinuousAt (fun y => StrongDual.toWeakDual (D y)) x) {C : Set E} :
    (0:StrongDual ℝ E) ∈ weakStarLimitingSubdifferential
      (fun y => extendedIndicator C y+(g y:EReal)) x ↔
      -D x ∈ weakStarLimitingNormalCone C x :=
  zero_mem_weakStarLimitingSubdifferential_indicator_add_iff hg hD

example (hg : ∀ᶠ y in 𝓝 x, HasFDerivAt g (D y) y)
    (hD : ContinuousAt D x) (hF : F x=⊤) :
    strongLimitingSubdifferential (fun y => F y+(g y:EReal)) x=∅ := by
  ext q
  rw [mem_strongLimitingSubdifferential_add_real_iff hg hD,
    strongLimitingSubdifferential_eq_empty_of_eq_top hF]
  simp

example (hg : ∀ᶠ y in 𝓝 x, HasFDerivAt g (D y) y)
    (hD : ContinuousAt (fun y => StrongDual.toWeakDual (D y)) x) (hF : F x=⊥) :
    weakStarLimitingSubdifferential (fun y => F y+(g y:EReal)) x=∅ := by
  ext q
  rw [mem_weakStarLimitingSubdifferential_add_real_iff hg hD,
    weakStarLimitingSubdifferential_eq_empty_of_eq_bot hF]
  simp

example (hg : ∀ᶠ y in 𝓝 x, HasFDerivAt g (D y) y)
    (hD : ContinuousAt D x) (hF : F x=⊥) :
    strongLimitingSubdifferential (fun y => F y+(g y:EReal)) x=∅ := by
  ext q
  rw [mem_strongLimitingSubdifferential_add_real_iff hg hD,
    strongLimitingSubdifferential_eq_empty_of_eq_bot hF]
  simp

example (hg : ∀ᶠ y in 𝓝 x, HasFDerivAt g (D y) y)
    (hD : ContinuousAt (fun y => StrongDual.toWeakDual (D y)) x) (hF : F x=⊤) :
    weakStarLimitingSubdifferential (fun y => F y+(g y:EReal)) x=∅ := by
  ext q
  rw [mem_weakStarLimitingSubdifferential_add_real_iff hg hD,
    weakStarLimitingSubdifferential_eq_empty_of_eq_top hF]
  simp

-- A nonzero affine perturbation checks the subtraction direction.
example (l : StrongDual ℝ E) (b : ℝ) :
    p ∈ strongLimitingSubdifferential (fun y => F y+((l y+b:ℝ):EReal)) x ↔
      p-l ∈ strongLimitingSubdifferential F x := by
  exact mem_strongLimitingSubdifferential_add_real_iff
    (Eventually.of_forall (fun y => l.hasFDerivAt.add_const b)) continuousAt_const
end Normed

abbrev twoPoints : Set ℝ := {0,1}
private def unitDual : StrongDual ℝ ℝ := ContinuousLinearMap.id ℝ ℝ
private theorem hid (y : ℝ) : HasFDerivAt (fun t : ℝ => t) unitDual y :=
  hasFDerivAt_id y

-- This set is nonconvex. At an isolated feasible point all duals are local
-- normals, so the constrained smooth criticality equivalence applies.
theorem twoPoints_nonconvex : ¬Convex ℝ twoPoints := by
  intro h
  have hh := h (by simp [twoPoints] : (0:ℝ)∈twoPoints)
    (by simp [twoPoints] : (1:ℝ)∈twoPoints)
    (by norm_num : (0:ℝ)≤1/2) (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)+1/2=1)
  norm_num [twoPoints] at hh

theorem affine_twoPoint_stationarity : (0:StrongDual ℝ ℝ) ∈
    strongLimitingSubdifferential (fun y => extendedIndicator twoPoints y+(y:EReal)) 0 := by
  apply (zero_mem_strongLimitingSubdifferential_indicator_add_iff
    (Eventually.of_forall hid) continuousAt_const).mpr
  apply frechetNormalCone_subset_strongLimitingNormalCone twoPoints 0
  rw [mem_frechetNormalCone_iff]
  refine ⟨by simp [twoPoints],fun ε hε => ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ)<1/2)] with y hy hyC
  have hy0 : y=0 := by
    simp only [twoPoints,mem_insert_iff,mem_singleton_iff] at hyC
    rcases hyC with h0|h1
    · exact h0
    · subst y
      norm_num [Metric.mem_ball,Real.dist_eq] at hy
  subst y
  simp

-- At a point outside the set both normal stationarity formulations fail.
example : (0:StrongDual ℝ ℝ) ∉ weakStarLimitingSubdifferential
    (fun y => extendedIndicator twoPoints y+(y:EReal)) (1/2:ℝ) := by
  rw [zero_mem_weakStarLimitingSubdifferential_indicator_add_iff
    (Eventually.of_forall hid) continuousAt_const,
    weakStarLimitingNormalCone_eq_empty_of_not_mem (by norm_num [twoPoints] : (1/2:ℝ)∉twoPoints)]
  simp

-- A field with a genuine neighbourhood restriction: the function changes its
-- formula outside the interval, and only the local derivative fact is supplied.
private def localAffine (y : ℝ) : ℝ := if |y|<1 then 3*y else 0
private theorem localAffine_derivative : ∀ᶠ y in 𝓝 (0:ℝ),
    HasFDerivAt localAffine ((3:ℝ) • unitDual) y := by
  have ho : IsOpen {y : ℝ | |y|<1} := isOpen_lt continuous_abs continuous_const
  filter_upwards [ho.mem_nhds (by norm_num : (0:ℝ)∈{y : ℝ | |y|<1})] with y hy
  have he : localAffine =ᶠ[𝓝 y] fun t : ℝ => 3*t := by
    filter_upwards [ho.mem_nhds hy] with t ht
    simp [localAffine,ht]
  have hd : HasFDerivAt (fun t : ℝ => 3*t) ((3:ℝ) • unitDual) y := by
    simpa only [smul_eq_mul] using (hid y).const_smul (3:ℝ)
  exact hd.congr_of_eventuallyEq he

example {F : ℝ → EReal} {p : StrongDual ℝ ℝ} :
    p ∈ strongLimitingSubdifferential (fun y => F y+(localAffine y:EReal)) 0 ↔
      p-(3:ℝ) • unitDual ∈ strongLimitingSubdifferential F 0 :=
  mem_strongLimitingSubdifferential_add_real_iff localAffine_derivative continuousAt_const

-- Actual affine singletons check the direction with a nonzero derivative.
private theorem linear_singleton (a x : ℝ) :
    strongLimitingSubdifferential (fun y : ℝ => ((a*y:ℝ):EReal)) x={a • unitDual} := by
  rw [strongLimitingSubdifferential_coe]
  exact strongLimitingSubdifferentialAt_eq_singleton_of_hasFDerivAt
    (Eventually.of_forall (fun y => by simpa only [smul_eq_mul] using (hid y).const_smul a))
    continuousAt_const

example : (5:ℝ) • unitDual-(3:ℝ) • unitDual ∈
    strongLimitingSubdifferential (fun y : ℝ => ((2*y:ℝ):EReal)) 0 := by
  apply (mem_strongLimitingSubdifferential_add_real_iff
    (F := fun y : ℝ => ((2*y:ℝ):EReal))
    (g := fun y : ℝ => 3*y) (D := fun _ => (3:ℝ) • unitDual)
    (p := (5:ℝ) • unitDual)
    (Eventually.of_forall (fun y => by simpa only [smul_eq_mul] using (hid y).const_smul (3:ℝ)))
    continuousAt_const).mp
  have he : (fun y : ℝ => ((2*y:ℝ):EReal)+((3*y:ℝ):EReal))=
      (fun y : ℝ => ((5*y:ℝ):EReal)) := by
    funext y;rw [←EReal.coe_add];congr 1;ring
  rw [he,linear_singleton]
  exact mem_singleton _

end OptlibRecovery.SubdifferentialCalculus
