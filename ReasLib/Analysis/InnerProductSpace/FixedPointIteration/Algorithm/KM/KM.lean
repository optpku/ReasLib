/-
Copyright (c) 2025 Jian Yu, Yifan Bai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, fixed-point-iterations-in-lean, Jian Yu, Yifan Bai
Source: https://github.com/TTony2019/fixed-point-iterations-in-lean
-/
import ReasLib.Analysis.InnerProductSpace.FixedPointIteration.Algorithm.KM.Lemma
import ReasLib.Analysis.InnerProductSpace.KrasnoselskiiMann

/-!
# Ambient Krasnosel’skiĭ–Mann trajectories

Krasnosel’skiĭ–Mann trajectories can be specified in a real inner product space
by their initial value and update equation. For a nonexpansive map preserving
a convex set, the results give Fejér monotonicity, decay of the residual, and
weak convergence to a fixed point under the respective hypotheses.
-/

open Filter Function Set TopologicalSpace Nonexpansive_operator KrasnoselskiiMann
open scoped BigOperators Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A Krasnosel’skiĭ–Mann trajectory for `T` with initial point `x0 ∈ D` and
real weights `α`, satisfying `x (n + 1) = x n + α n • (T (x n) - x n)`. -/
structure KM (D : Set H) (T : H → H) where
  x0 : H
  hx0 : x0 ∈ D
  α : ℕ → ℝ
  x : ℕ → H
  update : ∀ n, x (n + 1) = x n + α n • (T (x n) - x n)
  initial_value : x 0 = x0

/-- Constructs the Krasnosel’skiĭ–Mann trajectory for `T` from an initial point `x0 ∈ D`
and relaxation weights `α`. -/
def KM.ofInitial {D : Set H} (T : H → H) (x0 : H) (hx0 : x0 ∈ D) (α : ℕ → ℝ) :
    KM D T :=
  { x0 := x0
    hx0 := hx0
    α := α
    x := _root_.relaxedOperatorIteration (fun _ ↦ T) α x0
    update := _root_.relaxedOperatorIteration_succ (fun _ ↦ T) α x0
    initial_value := _root_.relaxedOperatorIteration_zero (fun _ ↦ T) α x0 }

/-- The initial iterate of a trajectory in `KM D T` belongs to `D`. -/
lemma x0_in_D {D : Set H} {T : H → H} (km : KM D T) : km.x 0 ∈ D := by
  rw [km.initial_value]; exact km.hx0

private theorem convexOrbit_coe_eq {D : Set H} {T : H → H} (hmap : MapsTo T D D)
    (km : KM D T) (hD : Convex ℝ D) (hα : ∀ n, km.α n ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    (convexOrbit hD (hmap.restrict T D D) km.α hα ⟨km.x0, km.hx0⟩ n : H) = km.x n := by
  induction n with
  | zero => rw [convexOrbit_zero, km.initial_value]
  | succ n ih => rw [convexOrbit_succ, MapsTo.val_restrict_apply, ih, km.update n]

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
private theorem fixedPoints_restrict_image {D : Set H} {T : H → H} (hmap : MapsTo T D D) :
    Subtype.val '' fixedPoints (hmap.restrict T D D) = Fix T ∩ D := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨mem_fixedPoints_iff.mpr (congrArg Subtype.val (mem_fixedPoints_iff.mp hz)), z.2⟩
  · rintro ⟨hy, hyD⟩
    exact ⟨⟨y, hyD⟩, mem_fixedPoints_iff.mpr (Subtype.ext (mem_fixedPoints_iff.mp hy)), rfl⟩

private theorem tendsto_weight_sum {α : ℕ → ℝ}
    (h : Tendsto (fun n => ∑ i ∈ Finset.range (n + 1), α i * (1 - α i)) atTop atTop) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, α i * (1 - α i)) atTop atTop :=
  (tendsto_add_atTop_iff_nat (f := fun n => ∑ i ∈ Finset.range n, α i * (1 - α i)) 1).mp h

/-- Every iterate belongs to the convex set `D` when `T` maps `D` into itself
and the relaxation weights lie in `[0, 1]`. -/
lemma x_in_D {D : Set H} {T : H → H} (h_Im_T_in_D : ∀ x ∈ D, T x ∈ D) (km : KM D T)
  (_hx0 : km.x 0 ∈ D) (hD : Convex ℝ D) (hα1 : ∀ n, km.α n ∈ Set.Icc (0 : ℝ) 1)
  (_hα2 : Tendsto (fun n => ∑ i ∈ Finset.range (n + 1), km.α i * (1 - km.α i)) atTop atTop)
  : ∀ n : ℕ, km.x n ∈ D := by
  intro n
  let hmap : MapsTo T D D := fun {x} hx ↦ h_Im_T_in_D x hx
  rw [← convexOrbit_coe_eq hmap km hD hα1 n]
  exact (convexOrbit hD (hmap.restrict T D D) km.α hα1 ⟨km.x0, km.hx0⟩ n).2

/-- For a nonexpansive self-map of a convex set with weights in `[0, 1]`, one
Krasnosel’skiĭ–Mann step decreases the squared distance to each fixed point `y ∈ D`
by at least `αₙ (1 - αₙ)‖T xₙ - xₙ‖²`. -/
lemma key_inequality {D : Set H} (T : H → H) (h_Im_T_in_D : ∀ x ∈ D, T x ∈ D)
  (hT : NonexpansiveOn T D) (km : KM D T) (hD : Convex ℝ D) (hα1 : ∀ n, km.α n ∈ Set.Icc (0 : ℝ) 1)
  (_hα2 : Tendsto (fun n => ∑ i ∈ Finset.range (n + 1), km.α i * (1 - km.α i)) atTop atTop) :
    ∀ (y : H) (_hy : y ∈ Fix T ∩ D) (n : ℕ), ‖km.x (n + 1) - y‖^2 ≤ ‖km.x n - y‖^2
      - km.α n * (1 - km.α n) * ‖T (km.x n) - km.x n‖^2 := by
  intro y hy n
  let hmap : MapsTo T D D := fun {x} hx ↦ h_Im_T_in_D x hx
  have hyImage : y ∈ Subtype.val '' fixedPoints (hmap.restrict T D D) := by
    rwa [fixedPoints_restrict_image hmap]
  obtain ⟨z, hz, rfl⟩ := hyImage
  simpa only [MapsTo.val_restrict_apply, convexOrbit_coe_eq hmap km hD hα1] using
    convexOrbit_sqdist_step_le hD (hmap.restrict T D D)
      (LipschitzOnWith.mapsToRestrict hmap hT) km.α hα1 ⟨km.x0, km.hx0⟩ ⟨z, hz⟩ n

/-- A Krasnosel’skiĭ–Mann trajectory for a nonexpansive self-map of a convex set
with weights in `[0, 1]` is Fejér monotone with respect to the fixed points in that set. -/
lemma Groetsch_theorem_i {D : Set H} (T : H → H) (h_Im_T_in_D : ∀ x ∈ D, T x ∈ D)
  (hT : NonexpansiveOn T D) (km : KM D T) (hD : Convex ℝ D) (hα1 : ∀ n, km.α n ∈ Set.Icc (0 : ℝ) 1)
  (_hα2 : Tendsto (fun n => ∑ i ∈ Finset.range (n + 1), km.α i * (1 - km.α i)) atTop atTop) :
    IsFejerMonotoneWithRespectTo km.x (Fix T ∩ D) := by
  let hmap : MapsTo T D D := fun {x} hx ↦ h_Im_T_in_D x hx
  simpa only [convexOrbit_coe_eq hmap km hD hα1, fixedPoints_restrict_image hmap] using
    convexOrbit_fejerMonotone hD (hmap.restrict T D D)
      (LipschitzOnWith.mapsToRestrict hmap hT) km.α hα1 ⟨km.x0, km.hx0⟩

/-- The residuals `T (km.x n) - km.x n` of a nonexpansive self-map of a convex
set with a fixed point tend to zero in norm when the relaxation weights lie in
`[0, 1]` and the partial sums of `αₙ (1 - αₙ)` diverge to infinity. -/
lemma Groetsch_theorem_ii {D : Set H} (T : H → H) (h_Im_T_in_D : ∀ x ∈ D, T x ∈ D)
  (hT_nonexpansive : NonexpansiveOn T D) (km : KM D T) (hD : Convex ℝ D) (hα1 : ∀ n, km.α n ∈ Set.Icc (0 : ℝ) 1)
  (hα2 : Tendsto (fun n => ∑ i ∈ Finset.range (n + 1), km.α i * (1 - km.α i)) atTop atTop)
  (fix_T_nonempty : (Fix T ∩ D).Nonempty) :
  (Tendsto (fun n ↦ ‖T (km.x n) - km.x n‖) atTop (𝓝 0)) := by
  let hmap : MapsTo T D D := fun {x} hx ↦ h_Im_T_in_D x hx
  have hfix : (fixedPoints (hmap.restrict T D D)).Nonempty := by
    rw [← fixedPoints_restrict_image hmap, image_nonempty] at fix_T_nonempty
    exact fix_T_nonempty
  have hres := convexOrbit_residual_tendsto_zero hD (hmap.restrict T D D)
    (LipschitzOnWith.mapsToRestrict hmap hT_nonexpansive) hfix km.α hα1
    (tendsto_weight_sum hα2) ⟨km.x0, km.hx0⟩
  simpa only [MapsTo.val_restrict_apply, convexOrbit_coe_eq hmap km hD hα1] using
    tendsto_zero_iff_norm_tendsto_zero.mp hres

/-- In a separable real Hilbert space, the Krasnosel’skiĭ–Mann trajectory
of a nonexpansive self-map of a closed convex set with a fixed point converges weakly
to a fixed point in the set when the weights lie in `[0, 1]` and the partial sums
of `αₙ (1 - αₙ)` diverge to infinity. -/
lemma Groetsch_theorem_iii [SeparableSpace H] [CompleteSpace H] {D : Set H}
  (hD_convex : Convex ℝ D) (hD_closed : IsClosed D) (T : H → H) (h_Im_T_in_D : ∀ x ∈ D, T x ∈ D)
  (hT : NonexpansiveOn T D) (km : KM D T) (hα1 : ∀ n, km.α n ∈ Set.Icc (0 : ℝ) 1)
  (hα2 : Tendsto (fun n => ∑ i ∈ Finset.range (n + 1), km.α i * (1 - km.α i)) atTop atTop)
  (fix_T_nonempty : (Fix T ∩ D).Nonempty) :
  ∃ y0 ∈ (Fix T ∩ D), WeakConverge km.x y0 := by
  let hmap : MapsTo T D D := fun {x} hx ↦ h_Im_T_in_D x hx
  have hfix : (fixedPoints (hmap.restrict T D D)).Nonempty := by
    rw [← fixedPoints_restrict_image hmap, image_nonempty] at fix_T_nonempty
    exact fix_T_nonempty
  obtain ⟨z, hz, hweak⟩ := convexOrbit_tendsto_weakly_to_fixedPoint hD_closed hD_convex
    (hmap.restrict T D D) (LipschitzOnWith.mapsToRestrict hmap hT) hfix km.α hα1
    (tendsto_weight_sum hα2) ⟨km.x0, km.hx0⟩
  have hzImage : (z : H) ∈ Subtype.val '' fixedPoints (hmap.restrict T D D) := ⟨z, hz, rfl⟩
  rw [fixedPoints_restrict_image hmap] at hzImage
  refine ⟨z, hzImage, ?_⟩
  simpa only [WeakConverge, Function.comp_def, convexOrbit_coe_eq hmap km hD_convex hα1]
    using hweak

/-- For a nonexpansive self-map of a closed convex set in a separable real Hilbert
space with a fixed point, the Krasnosel’skiĭ–Mann trajectory is Fejér monotone with
respect to the fixed points in the set, its residuals tend to zero in norm, and it
converges weakly to a fixed point in the set, provided the weights lie in `[0, 1]`
and the partial sums of `αₙ (1 - αₙ)` diverge to infinity. -/
theorem Groetsch_theorem [SeparableSpace H] [CompleteSpace H] {D : Set H}
  (hD1 : Convex ℝ D) (hD2 : IsClosed D) (T : H → H) (h_Im_T_in_D : ∀ x ∈ D, T x ∈ D)
  (hT : NonexpansiveOn T D) (km : KM D T) (fix_T_nonempty : (Fix T ∩ D).Nonempty)
  (hα1 : ∀ n, km.α n ∈ Set.Icc (0 : ℝ) 1)
  (hα2 : Tendsto (fun n => ∑ i ∈ Finset.range (n + 1), km.α i * (1 - km.α i)) atTop atTop) :
    IsFejerMonotoneWithRespectTo km.x (Fix T ∩ D)
    ∧ (Tendsto (fun n ↦ ‖T (km.x n) - km.x n‖) atTop (𝓝 0))
    ∧ ∃ y0 ∈ (Fix T ∩ D), WeakConverge km.x y0 :=
      ⟨
        Groetsch_theorem_i T h_Im_T_in_D hT km hD1 hα1 hα2,
        Groetsch_theorem_ii  T h_Im_T_in_D hT km hD1 hα1 hα2 fix_T_nonempty,
        Groetsch_theorem_iii hD1 hD2 T h_Im_T_in_D hT km hα1 hα2 fix_T_nonempty
      ⟩
