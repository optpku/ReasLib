/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Proximal.Bregman
public import ReasLib.Analysis.Convex.StandardSimplex
public import ReasLib.Analysis.Optimization.EntropyBregman
import ReasLib.Analysis.Convex.Entropy
import ReasLib.Analysis.Convex.MulLog
import ReasLib.Analysis.Convex.Softmax
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Ring

/-!
# Entropy Bregman proximal mapping on the simplex

For the entropy potential `log n + ∑ i, xᵢ log xᵢ`, a positive simplex base
point `z`, and a dual direction with coordinates `gᵢ`, the linearly tilted
Bregman objective has a unique minimizer. It is the softmax of
`log zᵢ - gᵢ`, so its coordinates are the weights `zᵢ exp(-gᵢ)`
normalized to sum to one.

## References

* Yurii Nesterov, *Smooth minimization of non-smooth functions*, Section 5.
-/

public section

open scoped BigOperators

namespace Optimization

/-- On the standard simplex, the linear tilt of the entropy Bregman divergence from a
positive base point is the coordinate entropy sum plus a linear term and a base-point constant. -/
lemma entropyBregmanObjective_eq_sum (n : ℕ) (z : standardSimplex ℝ (Fin n))
    (g : Module.Dual ℝ (Fin n → ℝ)) (hz_pos : ∀ i, 0 < z.1 i) :
    let d : (Fin n → ℝ) → ℝ :=
      fun x => Real.log (n : ℝ) + ∑ i, x i * Real.log (x i)
    let gcoord : Fin n → ℝ := fun i => g (fun j => if j = i then (1 : ℝ) else 0)
    ∀ x ∈ standardSimplex ℝ (Fin n),
      g (x - z.1) + ReasLib.bregmanDivergence d z.1 x =
        (∑ i, x i * Real.log (x i)) + ∑ i, x i * (gcoord i - Real.log (z.1 i)) -
          ∑ i, z.1 i * gcoord i := by
  classical
  intro d gcoord x hx
  have hpair :
      g (x - z.1) =
        (∑ i : Fin n, x i * gcoord i) - ∑ i : Fin n, z.1 i * gcoord i := by
    have hpair' :
        g (x - z.1) = ∑ i : Fin n, gcoord i * (x i - z.1 i) := by
      simpa [gcoord, eq_comm, smul_eq_mul, mul_comm] using
        (LinearMap.pi_apply_eq_sum_univ g (x - z.1))
    calc
      g (x - z.1) = ∑ i : Fin n, gcoord i * (x i - z.1 i) := hpair'
      _ = (∑ i : Fin n, gcoord i * x i) - ∑ i : Fin n, gcoord i * z.1 i := by
            simp [mul_sub, Finset.sum_sub_distrib]
      _ = (∑ i : Fin n, x i * gcoord i) - ∑ i : Fin n, z.1 i * gcoord i := by
            simp [mul_comm]
  have hbreg :
      ReasLib.bregmanDivergence d z.1 x =
        (∑ i : Fin n, x i * Real.log (x i)) - ∑ i : Fin n, x i * Real.log (z.1 i) := by
    have hbreg' :=
      ReasLib.bregmanDivergence_entropy_eq_kl (n := n) (z := z) (x := x) hx hz_pos
    have hz_ne : ∀ i, z.1 i ≠ 0 := fun i => ne_of_gt (hz_pos i)
    calc
      ReasLib.bregmanDivergence d z.1 x = ∑ i, x i * Real.log (x i / z.1 i) := by
        exact hbreg'
      _ = ∑ i, (x i * Real.log (x i) - x i * Real.log (z.1 i)) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        exact Real.mul_log_div_eq_sub (z.1 i) (x i) (hz_ne i)
      _ =
          (∑ i : Fin n, x i * Real.log (x i)) - ∑ i : Fin n, x i * Real.log (z.1 i) := by
        simp [Finset.sum_sub_distrib]
  have hlin :
      ∑ i : Fin n, x i * (gcoord i - Real.log (z.1 i)) =
        (∑ i : Fin n, x i * gcoord i) - ∑ i : Fin n, x i * Real.log (z.1 i) := by
    calc
      ∑ i : Fin n, x i * (gcoord i - Real.log (z.1 i)) =
          ∑ i : Fin n, (x i * gcoord i - x i * Real.log (z.1 i)) := by
            refine Finset.sum_congr rfl ?_
            intro i _
            ring
      _ =
          (∑ i : Fin n, x i * gcoord i) - ∑ i : Fin n, x i * Real.log (z.1 i) := by
            simp [Finset.sum_sub_distrib]
  calc
    g (x - z.1) + ReasLib.bregmanDivergence d z.1 x =
        (∑ i : Fin n, x i * gcoord i) - ∑ i : Fin n, z.1 i * gcoord i +
          ((∑ i : Fin n, x i * Real.log (x i)) - ∑ i : Fin n, x i * Real.log (z.1 i)) := by
          rw [hpair, hbreg]
    _ =
        (∑ i : Fin n, x i * Real.log (x i)) +
            ((∑ i : Fin n, x i * gcoord i) - ∑ i : Fin n, x i * Real.log (z.1 i)) -
          ∑ i : Fin n, z.1 i * gcoord i := by
          ring
    _ =
        (∑ i : Fin n, x i * Real.log (x i)) + ∑ i : Fin n, x i * (gcoord i - Real.log (z.1 i)) -
          ∑ i : Fin n, z.1 i * gcoord i := by
          simp [hlin]

/-- At a positive simplex base point, softmax of the log base coordinates minus the dual
coordinates is feasible and minimizes the linearly tilted entropy Bregman divergence. -/
lemma entropyBregmanObjective_softmax_isMinOn (n : ℕ) (z : standardSimplex ℝ (Fin n))
    (g : Module.Dual ℝ (Fin n → ℝ)) (hz_pos : ∀ i, 0 < z.1 i) :
    let d : (Fin n → ℝ) → ℝ :=
      fun x => Real.log (n : ℝ) + ∑ i, x i * Real.log (x i)
    let gcoord : Fin n → ℝ := fun i => g (fun j => if j = i then (1 : ℝ) else 0)
    let s : Fin n → ℝ := fun i => Real.log (z.1 i) - gcoord i
    let u : Fin n → ℝ := fun i => Real.exp (s i) / (∑ j, Real.exp (s j))
    u ∈ standardSimplex ℝ (Fin n) ∧
      IsMinOn (fun x => g (x - z.1) + ReasLib.bregmanDivergence d z.1 x) (standardSimplex ℝ (Fin n)) u := by
  intro d gcoord s u
  have hu : u ∈ standardSimplex ℝ (Fin n) :=
    @softmax_point_mem_stdSimplex n (neZero_of_mem_stdSimplex z.property) s
  have hobjective (x : Fin n → ℝ) (hx : x ∈ standardSimplex ℝ (Fin n)) :
      g (x - z.1) + ReasLib.bregmanDivergence d z.1 x =
        entropy_linear_objective s x - ∑ i, z.1 i * gcoord i := by
    rw [show g (x - z.1) + ReasLib.bregmanDivergence d z.1 x =
        (∑ i, x i * Real.log (x i)) + ∑ i, x i * (gcoord i - Real.log (z.1 i)) -
          ∑ i, z.1 i * gcoord i from entropyBregmanObjective_eq_sum n z g hz_pos x hx]
    have hsum : (∑ i, x i * (gcoord i - Real.log (z.1 i))) = -(∑ i, s i * x i) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun i _ => by dsimp [s]; ring)
    rw [entropy_linear_objective, hsum, sub_eq_add_neg (∑ i, x i * Real.log (x i))]
  refine ⟨hu, isMinOn_iff.mpr ?_⟩
  intro x hx
  rw [hobjective u hu, hobjective x hx]
  exact sub_le_sub_right (entropyLinearObjective_softmax_le s x hx) _

/-- For every feasible base point and linear functional, the linearly tilted entropy
Bregman divergence is strictly convex on the standard simplex. -/
lemma strictConvexOn_entropyBregmanObjective (n : ℕ) (z : standardSimplex ℝ (Fin n))
    (g : Module.Dual ℝ (Fin n → ℝ)) :
    let d : (Fin n → ℝ) → ℝ :=
      fun x => Real.log (n : ℝ) + ∑ i, x i * Real.log (x i)
    StrictConvexOn ℝ (standardSimplex ℝ (Fin n))
      (fun x => g (x - z.1) + ReasLib.bregmanDivergence d z.1 x) := by
  intro d
  have hconvex := convex_standardSimplex ℝ (Fin n)
  have hentropy : StrictConvexOn ℝ (standardSimplex ℝ (Fin n)) (entropyFunction n) :=
    (entropyFunction_strongConvexOn_stdSimplex n).strictConvexOn zero_lt_one
  have hd : StrictConvexOn ℝ (standardSimplex ℝ (Fin n)) d := by
    have hd_eq : d = entropyFunction n + fun _ => Real.log (n : ℝ) := by
      funext x
      change Real.log (n : ℝ) + (∑ i, x i * Real.log (x i)) =
        entropyFunction n x + Real.log (n : ℝ)
      rw [entropyFunction_apply]
      exact add_comm _ _
    rw [hd_eq]
    exact hentropy.add_const (Real.log (n : ℝ))
  let s : Module.Dual ℝ (Fin n → ℝ) := g - (fderiv ℝ d z.1).toLinearMap
  have hlin := (s.convexOn hconvex).add_const (-s z.1)
  have hstrict := (hd.add_convexOn hlin).add_const (-d z.1)
  have hrewrite :
      (fun x => g (x - z.1) + ReasLib.bregmanDivergence d z.1 x) =
        fun x => (d x + (s x + (-s z.1))) + (-d z.1) := by
    funext x
    simp only [ReasLib.bregmanDivergence_eq_sub_fderiv, s, LinearMap.sub_apply, map_sub,
      ContinuousLinearMap.coe_coe]
    ring
  rw [hrewrite]
  exact hstrict

/-- The Bregman prox for the entropy potential `log n + ∑ i, x i * log (x i)` at a
positive simplex point has coordinates proportional to the base coordinates multiplied by
the exponentials of the negated dual coordinates. -/
theorem bregmanProx_entropy_apply (n : ℕ) (z : standardSimplex ℝ (Fin n))
    (g : Module.Dual ℝ (Fin n → ℝ)) (hz_pos : ∀ i, 0 < z.1 i) :
    let d : (Fin n → ℝ) → ℝ :=
      fun x => Real.log (n : ℝ) + ∑ i, x i * Real.log (x i)
    let gcoord : Fin n → ℝ := fun i => g (fun j => if j = i then (1 : ℝ) else 0)
    ∀ i : Fin n,
      (bregmanProx (standardSimplex ℝ (Fin n)) d z g : Fin n → ℝ) i =
        z.1 i * Real.exp (-gcoord i) / (∑ j, z.1 j * Real.exp (-gcoord j)) := by
  classical
  intro d gcoord i
  let s : Fin n → ℝ := fun j => Real.log (z.1 j) - gcoord j
  let u : Fin n → ℝ := fun j => Real.exp (s j) / (∑ k, Real.exp (s k))
  have hu_min :
      u ∈ standardSimplex ℝ (Fin n) ∧
        IsMinOn (fun x => g (x - z.1) + ReasLib.bregmanDivergence d z.1 x)
          (standardSimplex ℝ (Fin n)) u := by
    simpa [d, gcoord, s, u] using
      (entropyBregmanObjective_softmax_isMinOn (n := n) (z := z) (g := g) (hz_pos := hz_pos))
  have hmin_exists :
      ∃ x : (standardSimplex ℝ (Fin n)),
        IsMinOn (fun x : Fin n → ℝ => g (x - z.1) + ReasLib.bregmanDivergence d z.1 x)
          (standardSimplex ℝ (Fin n)) x := by
    exact ⟨⟨u, hu_min.1⟩, hu_min.2⟩
  have hmin_VQ :
      IsMinOn (fun x : Fin n → ℝ => g (x - z.1) + ReasLib.bregmanDivergence d z.1 x)
        (standardSimplex ℝ (Fin n)) (bregmanProx (standardSimplex ℝ (Fin n)) d z g) := by
    exact bregmanProx_isMinOn z g hmin_exists
  have hstrict :
      StrictConvexOn ℝ (standardSimplex ℝ (Fin n))
        (fun x => g (x - z.1) + ReasLib.bregmanDivergence d z.1 x) := by
    simpa [d] using
      (strictConvexOn_entropyBregmanObjective (n := n) (z := z) (g := g))
  have hVQ_eq_u :
      (bregmanProx (standardSimplex ℝ (Fin n)) d z g : Fin n → ℝ) = u := by
    refine StrictConvexOn.eq_of_isMinOn hstrict hmin_VQ hu_min.2 ?_ ?_
    · exact (bregmanProx (standardSimplex ℝ (Fin n)) d z g).property
    · exact hu_min.1
  have hsimp : ∀ j, Real.exp (s j) = z.1 j * Real.exp (-gcoord j) := by
    intro j
    have hzj : 0 < z.1 j := hz_pos j
    calc
      Real.exp (s j) = Real.exp (Real.log (z.1 j) - gcoord j) := by rfl
      _ = Real.exp (Real.log (z.1 j)) / Real.exp (gcoord j) := by
            simp [Real.exp_sub]
      _ = z.1 j / Real.exp (gcoord j) := by
            simp [Real.exp_log hzj]
      _ = z.1 j * Real.exp (-gcoord j) := by
            simp [Real.exp_neg, div_eq_mul_inv]
  have hu_i :
      u i = z.1 i * Real.exp (-gcoord i) / (∑ j, z.1 j * Real.exp (-gcoord j)) := by
    simp [u, hsimp]
  simp [hVQ_eq_u, hu_i]

end Optimization
