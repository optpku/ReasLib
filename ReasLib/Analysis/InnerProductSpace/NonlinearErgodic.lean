/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import ReasLib.Logic.Function.FixedPoints
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import ReasLib.Analysis.Convex.WeakClosed
import ReasLib.Analysis.InnerProductSpace.Barycenter
import ReasLib.Analysis.InnerProductSpace.Demiclosed
import ReasLib.Analysis.InnerProductSpace.Fejer

/-! # Cesàro averages of nonexpansive Picard orbits -/

public section

open Filter
open scoped BigOperators Topology

universe u

section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {D : Set H}

namespace Function

/-- The Cesàro averages of the Picard orbit of a self-map of `D`, including the initial point. -/
@[expose] noncomputable def cesaroIterates (T : D → D) (x₀ : D) : ℕ → H :=
  fun n ↦ (1 / (n + 1 : ℝ)) • Finset.sum (Finset.range (n + 1)) (fun k ↦ ((T^[k]) x₀ : H))

/-- The `n`th Cesàro average is the uniformly weighted sum of the first `n + 1` Picard iterates. -/
theorem cesaroIterates_apply (T : D → D) (x₀ : D) (n : ℕ) :
    cesaroIterates T x₀ n =
      (1 / (n + 1 : ℝ)) • Finset.sum (Finset.range (n + 1)) (fun k ↦ ((T^[k]) x₀ : H)) :=
  rfl

-- Proof sketch: each iterate `((T^[k]) x₀ : H)` lies in `D`; the coefficients `1 / (n + 1)` are
-- nonnegative and sum to `1`, so convexity of `D` keeps their finite average inside `D`.
/-- The Cesàro averages of the Picard iterates of a self-map of a convex set remain in that set. -/
theorem cesaroIterates_mem (hD_convex : Convex ℝ D) (T : D → D) (x₀ : D) (n : ℕ) :
    cesaroIterates T x₀ n ∈ D := by
  have hweight_nonneg :
      ∀ k ∈ Finset.range (n + 1), 0 ≤ (1 / (n + 1 : ℝ)) := by
    intro k hk
    positivity
  have hweight_sum :
      Finset.sum (Finset.range (n + 1)) (fun _ ↦ (1 / (n + 1 : ℝ))) = 1 := by
    have hnp1 : (n + 1 : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.succ_ne_zero n)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    field_simp [hnp1]
  -- Every Picard iterate already lies in `D`, so convexity keeps their uniform average in `D`.
  simpa [cesaroIterates, Finset.smul_sum] using
    hD_convex.sum_mem hweight_nonneg hweight_sum (fun k hk ↦ ((T^[k]) x₀).2)

end Function

end

open Function

section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {D : Set H}

omit [CompleteSpace H] in
/-- The shifted Cesàro average minus the original average is the final orbit point minus the
initial point, scaled by the common weight. -/
private lemma shifted_cesaroIterates_sub_eq_endpoint_difference
    {T : D → D} (x₀ : D) (n : ℕ) :
    ((1 / (n + 1 : ℝ)) • Finset.sum (Finset.range (n + 1)) (fun k ↦ ((T^[k + 1]) x₀ : H))) -
        cesaroIterates T x₀ n =
      (1 / (n + 1 : ℝ)) • (((T^[n + 1]) x₀ : H) - (x₀ : H)) := by
  let u : ℕ → H := fun k ↦ ((T^[k]) x₀ : H)
  have hsum :
      Finset.sum (Finset.range (n + 1)) (fun k ↦ u (k + 1)) -
          Finset.sum (Finset.range (n + 1)) u =
        u (n + 1) - u 0 := by
    -- Rewrite the two finite sums as one sum of differences and telescope the resulting chain.
    calc
      Finset.sum (Finset.range (n + 1)) (fun k ↦ u (k + 1)) -
          Finset.sum (Finset.range (n + 1)) u
          = Finset.sum (Finset.range (n + 1)) (fun k ↦ u (k + 1) - u k) := by
              rw [← Finset.sum_sub_distrib]
      _ = Finset.sum (Finset.range (n + 1)) (fun k ↦ -(u k - u (k + 1))) := by
            refine Finset.sum_congr rfl ?_
            intro k hk
            abel_nf
      _ = -Finset.sum (Finset.range (n + 1)) (fun k ↦ u k - u (k + 1)) := by
            rw [Finset.sum_neg_distrib]
      _ = -(u 0 - u (n + 1)) := by
            rw [Finset.sum_range_sub']
      _ = u (n + 1) - u 0 := by
            abel_nf
  -- Factor out the common Cesàro weight and substitute the telescoped endpoint difference.
  calc
    ((1 / (n + 1 : ℝ)) • Finset.sum (Finset.range (n + 1)) (fun k ↦ ((T^[k + 1]) x₀ : H))) -
        cesaroIterates T x₀ n
        =
      (1 / (n + 1 : ℝ)) •
        (Finset.sum (Finset.range (n + 1)) (fun k ↦ u (k + 1)) -
          Finset.sum (Finset.range (n + 1)) u) := by
            rw [cesaroIterates, ← smul_sub]
    _ = (1 / (n + 1 : ℝ)) • (u (n + 1) - u 0) := by
          rw [hsum]
    _ = (1 / (n + 1 : ℝ)) • (((T^[n + 1]) x₀ : H) - (x₀ : H)) := by
          simp [u]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- The difference of two pairwise squared-distance sums over consecutive blocks of a sequence
telescopes to the terms involving the two endpoints. -/
private lemma pairwise_shifted_sqdist_gap_eq_endpoint_sum
    (u : ℕ → H) (n : ℕ) :
    (1 / 2 : ℝ) *
        Finset.sum (Finset.range (n + 1)) (fun k ↦
          Finset.sum (Finset.range (n + 1)) (fun l ↦
            ‖u k - u l‖ ^ 2 - ‖u (k + 1) - u (l + 1)‖ ^ 2)) =
      Finset.sum (Finset.range n) (fun k ↦
        ‖u (k + 1) - u 0‖ ^ 2 - ‖u (k + 1) - u (n + 1)‖ ^ 2) := by
  let a : ℕ → ℕ → ℝ := fun k l ↦ ‖u k - u l‖ ^ 2
  have hsymm : ∀ k l, a k l = a l k := by
    intro k l
    simp [a, norm_sub_rev]
  have hdiag : ∀ k, a k k = 0 := by
    intro k
    simp [a]
  have hmain :
      Finset.sum (Finset.range (n + 1)) (fun k ↦
          Finset.sum (Finset.range (n + 1)) (fun l ↦ a k l - a (k + 1) (l + 1))) =
        (2 : ℝ) *
          Finset.sum (Finset.range n) (fun k ↦ a (k + 1) 0 - a (k + 1) (n + 1)) := by
    let v : ℕ → ℝ := fun k ↦ Finset.sum (Finset.range n) (fun l ↦ a k (l + 1))
    have hinner :
        ∀ k,
          Finset.sum (Finset.range (n + 1)) (fun l ↦ a k l - a (k + 1) (l + 1)) =
            a k 0 + (v k - v (k + 1)) - a (k + 1) (n + 1) := by
      intro k
      -- Split the inner row sum into the left boundary, the common interior block, and the right
      -- boundary of the shifted square.
      calc
        Finset.sum (Finset.range (n + 1)) (fun l ↦ a k l - a (k + 1) (l + 1))
            = Finset.sum (Finset.range (n + 1)) (fun l ↦ a k l) -
                Finset.sum (Finset.range (n + 1)) (fun l ↦ a (k + 1) (l + 1)) := by
                  rw [← Finset.sum_sub_distrib]
        _ = (Finset.sum (Finset.range n) (fun l ↦ a k (l + 1)) + a k 0) -
              (Finset.sum (Finset.range n) (fun l ↦ a (k + 1) (l + 1)) + a (k + 1) (n + 1)) := by
                rw [Finset.sum_range_succ', Finset.sum_range_succ]
        _ = a k 0 + (v k - v (k + 1)) - a (k + 1) (n + 1) := by
              simp [v]
              ring
    calc
      Finset.sum (Finset.range (n + 1)) (fun k ↦
          Finset.sum (Finset.range (n + 1)) (fun l ↦ a k l - a (k + 1) (l + 1)))
          = Finset.sum (Finset.range (n + 1)) (fun k ↦ a k 0 + (v k - v (k + 1)) - a (k + 1) (n + 1)) := by
                refine Finset.sum_congr rfl ?_
                intro k hk
                rw [hinner k]
      _ = Finset.sum (Finset.range (n + 1)) (fun k ↦ a k 0) +
            Finset.sum (Finset.range (n + 1)) (fun k ↦ (v k - v (k + 1))) -
            Finset.sum (Finset.range (n + 1)) (fun k ↦ a (k + 1) (n + 1)) := by
              rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = (Finset.sum (Finset.range n) (fun k ↦ a (k + 1) 0) + a 0 0) +
            (v 0 - v (n + 1)) -
            (Finset.sum (Finset.range n) (fun k ↦ a (k + 1) (n + 1)) + a (n + 1) (n + 1)) := by
              rw [Finset.sum_range_succ', Finset.sum_range_sub', Finset.sum_range_succ]
      _ = (Finset.sum (Finset.range n) (fun k ↦ a (k + 1) 0) + a 0 0) +
            ((Finset.sum (Finset.range n) (fun k ↦ a (k + 1) 0)) -
              (Finset.sum (Finset.range n) (fun k ↦ a (k + 1) (n + 1)))) -
            (Finset.sum (Finset.range n) (fun k ↦ a (k + 1) (n + 1)) + a (n + 1) (n + 1)) := by
              have hv0 :
                  v 0 = Finset.sum (Finset.range n) (fun k ↦ a (k + 1) 0) := by
                simp [v]
                refine Finset.sum_congr rfl ?_
                intro k hk
                rw [hsymm 0 (k + 1)]
              have hvn :
                  v (n + 1) = Finset.sum (Finset.range n) (fun k ↦ a (k + 1) (n + 1)) := by
                simp [v]
                refine Finset.sum_congr rfl ?_
                intro k hk
                rw [hsymm (n + 1) (k + 1)]
              rw [hv0, hvn]
      _ = (2 : ℝ) * Finset.sum (Finset.range n) (fun k ↦ a (k + 1) 0 - a (k + 1) (n + 1)) := by
            simp [hdiag]
            ring
  -- The distance matrix is symmetric, so the surviving boundary strips appear twice.
  calc
    (1 / 2 : ℝ) *
        Finset.sum (Finset.range (n + 1)) (fun k ↦
          Finset.sum (Finset.range (n + 1)) (fun l ↦
            ‖u k - u l‖ ^ 2 - ‖u (k + 1) - u (l + 1)‖ ^ 2))
        = (1 / 2 : ℝ) *
            ((2 : ℝ) * Finset.sum (Finset.range n) (fun k ↦ a (k + 1) 0 - a (k + 1) (n + 1))) := by
              rw [hmain]
    _ = Finset.sum (Finset.range n) (fun k ↦ a (k + 1) 0 - a (k + 1) (n + 1)) := by ring
    _ = Finset.sum (Finset.range n) (fun k ↦
          ‖u (k + 1) - u 0‖ ^ 2 - ‖u (k + 1) - u (n + 1)‖ ^ 2) := by
            simp [a]

/-- For a nonexpansive self-map of a convex set, the squared distance between the image of a
Cesàro orbit average and the shifted average is bounded by a weighted sum of differences of
squared distances to the orbit endpoints. -/
private theorem sq_norm_T_cesaroIterates_sub_shifted_average_le
    (hD_convex : Convex ℝ D) {T : D → D} (hT : LipschitzWith 1 T) (x₀ : D) (n : ℕ) :
    ‖(T ⟨cesaroIterates T x₀ n, cesaroIterates_mem hD_convex T x₀ n⟩ : H) -
        (1 / (n + 1 : ℝ)) • Finset.sum (Finset.range (n + 1)) (fun k ↦ ((T^[k + 1]) x₀ : H))‖ ^ 2 ≤
      (1 / (n + 1 : ℝ)) ^ 2 *
        Finset.sum (Finset.range n)
          (fun k ↦ ‖((T^[k + 1]) x₀ : H) - (x₀ : H)‖ ^ 2 -
            ‖((T^[k + 1]) x₀ : H) - ((T^[n + 1]) x₀ : H)‖ ^ 2) := by
  -- Extend the subtype self-map to an ambient map that agrees with it on `D`.
  let S : H → H :=
    Function.extend Subtype.val (fun z : D ↦ (T z : H)) (fun _ ↦ (x₀ : H))
  let x : ℕ → H := fun k ↦ ((T^[k]) x₀ : H)
  let α : ℕ → ℝ := fun _ ↦ 1 / (n + 1 : ℝ)
  have hS_lipschitz : LipschitzOnWith 1 S D := by
    intro x₁ hx₁ x₂ hx₂
    have hx₁_ext : S x₁ = (T ⟨x₁, hx₁⟩ : H) := by
      simpa [S] using
        (Subtype.val_injective.extend_apply (fun z : D ↦ (T z : H)) (fun _ ↦ (x₀ : H))
          ⟨x₁, hx₁⟩)
    have hx₂_ext : S x₂ = (T ⟨x₂, hx₂⟩ : H) := by
      simpa [S] using
        (Subtype.val_injective.extend_apply (fun z : D ↦ (T z : H)) (fun _ ↦ (x₀ : H))
          ⟨x₂, hx₂⟩)
    -- On points of `D`, the ambient extension coincides with the original nonexpansive map.
    rw [hx₁_ext, hx₂_ext]
    simpa [Subtype.edist_eq] using hT.edist_le_mul ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
  have hy :
      cesaroIterates T x₀ n =
        Finset.sum (Finset.range (n + 1)) (fun k ↦ α k • x k) := by
    -- The Cesàro average is exactly the weighted barycenter with uniform coefficients.
    simp [cesaroIterates, α, x, Finset.smul_sum]
  have hα_nonneg : ∀ k ∈ Finset.range (n + 1), 0 ≤ α k := by
    intro k hk
    positivity
  have hα_sum : Finset.sum (Finset.range (n + 1)) (fun k ↦ α k) = 1 := by
    have hnp1 : (n + 1 : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.succ_ne_zero n)
    rw [show (fun k ↦ α k) = fun _ ↦ (1 / (n + 1 : ℝ)) by
      funext k
      simp [α]]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    field_simp [hnp1]
  have hx_mem : ∀ k ∈ Finset.range (n + 1), x k ∈ D := by
    intro k hk
    exact ((T^[k]) x₀).2
  have hS_cesaro :
      S (cesaroIterates T x₀ n) =
        (T ⟨cesaroIterates T x₀ n, cesaroIterates_mem hD_convex T x₀ n⟩ : H) := by
    -- The barycenter lies in `D`, so the ambient extension reduces back to `T`.
    simpa [S] using
      (Subtype.val_injective.extend_apply (fun z : D ↦ (T z : H)) (fun _ ↦ (x₀ : H))
        ⟨cesaroIterates T x₀ n, cesaroIterates_mem hD_convex T x₀ n⟩)
  have hS_iter : ∀ k, S (x k) = x (k + 1) := by
    intro k
    -- Each Picard iterate stays in `D`, so one more application of the extension gives the next
    -- iterate in the orbit.
    calc
      S (x k) = (T ((T^[k]) x₀) : H) := by
        simp [S, x]
      _ = x (k + 1) := by
        simp [x, Function.iterate_succ_apply']
  have hraw :=
    zarantonello_weighted_nonexpansive_inequality
      (s := Finset.range (n + 1)) (D := D) hD_convex S x α (cesaroIterates T x₀ n)
      hy hα_nonneg hα_sum hx_mem hS_lipschitz
  have hsum_shift :
      Finset.sum (Finset.range (n + 1)) (fun k ↦ α k • S (x k)) =
        (1 / (n + 1 : ℝ)) •
          Finset.sum (Finset.range (n + 1)) (fun k ↦ ((T^[k + 1]) x₀ : H)) := by
    -- Rewrite each shifted image term using the ambient extension, then factor out the constant
    -- weight.
    calc
      Finset.sum (Finset.range (n + 1)) (fun k ↦ α k • S (x k))
          = Finset.sum (Finset.range (n + 1))
              (fun k ↦ (1 / (n + 1 : ℝ)) • ((T^[k + 1]) x₀ : H)) := by
                refine Finset.sum_congr rfl ?_
                intro k hk
                change α k • S (x k) = α k • x (k + 1)
                exact congrArg (fun y ↦ α k • y) (hS_iter k)
      _ = (1 / (n + 1 : ℝ)) •
            Finset.sum (Finset.range (n + 1)) (fun k ↦ ((T^[k + 1]) x₀ : H)) := by
              rw [Finset.smul_sum]
  let rhs : ℝ :=
    (1 / 2 : ℝ) * Finset.sum (Finset.range (n + 1)) (fun k ↦
      Finset.sum (Finset.range (n + 1)) (fun l ↦
        α k * α l * (‖x k - x l‖ ^ 2 - ‖x (k + 1) - x (l + 1)‖ ^ 2)))
  have hbound :
      ‖(T ⟨cesaroIterates T x₀ n, cesaroIterates_mem hD_convex T x₀ n⟩ : H) -
          (1 / (n + 1 : ℝ)) •
            Finset.sum (Finset.range (n + 1)) (fun k ↦ ((T^[k + 1]) x₀ : H))‖ ^ 2
        ≤ rhs := by
    convert hraw using 1
    · rw [hS_cesaro, hsum_shift]
    · dsimp [rhs]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro k hk
      refine Finset.sum_congr rfl ?_
      intro l hl
      rw [hS_iter k, hS_iter l]
  -- Pull the constant weight square out of the double sum, then collapse the shifted matrix gap to
  -- the squared-distance terms involving the endpoints.
  calc
    ‖(T ⟨cesaroIterates T x₀ n, cesaroIterates_mem hD_convex T x₀ n⟩ : H) -
        (1 / (n + 1 : ℝ)) •
          Finset.sum (Finset.range (n + 1)) (fun k ↦ ((T^[k + 1]) x₀ : H))‖ ^ 2
        ≤
      rhs := hbound
    _ =
      (1 / (n + 1 : ℝ)) ^ 2 *
        ((1 / 2 : ℝ) *
          Finset.sum (Finset.range (n + 1)) (fun k ↦
            Finset.sum (Finset.range (n + 1)) (fun l ↦
              ‖x k - x l‖ ^ 2 - ‖x (k + 1) - x (l + 1)‖ ^ 2))) := by
            dsimp [rhs]
            calc
              (1 / 2 : ℝ) *
                  Finset.sum (Finset.range (n + 1)) (fun k ↦
                    Finset.sum (Finset.range (n + 1)) (fun l ↦
                      α k * α l *
                        (‖x k - x l‖ ^ 2 - ‖x (k + 1) - x (l + 1)‖ ^ 2)))
                  =
                (1 / 2 : ℝ) *
                  Finset.sum (Finset.range (n + 1)) (fun k ↦
                    Finset.sum (Finset.range (n + 1)) (fun l ↦
                      ((1 / (n + 1 : ℝ)) ^ 2) *
                        (‖x k - x l‖ ^ 2 - ‖x (k + 1) - x (l + 1)‖ ^ 2))) := by
                          congr 1
                          refine Finset.sum_congr rfl ?_
                          intro k hk
                          refine Finset.sum_congr rfl ?_
                          intro l hl
                          have hαsq : α k * α l = (1 / (n + 1 : ℝ)) ^ 2 := by
                            simp [α, pow_two]
                          rw [hαsq]
              _ =
                (1 / 2 : ℝ) *
                  (((1 / (n + 1 : ℝ)) ^ 2) *
                    Finset.sum (Finset.range (n + 1)) (fun k ↦
                      Finset.sum (Finset.range (n + 1)) (fun l ↦
                        ‖x k - x l‖ ^ 2 - ‖x (k + 1) - x (l + 1)‖ ^ 2))) := by
                          congr 1
                          rw [Finset.mul_sum]
                          refine Finset.sum_congr rfl ?_
                          intro k hk
                          rw [Finset.mul_sum]
              _ =
                (1 / (n + 1 : ℝ)) ^ 2 *
                  ((1 / 2 : ℝ) *
                    Finset.sum (Finset.range (n + 1)) (fun k ↦
                      Finset.sum (Finset.range (n + 1)) (fun l ↦
                        ‖x k - x l‖ ^ 2 - ‖x (k + 1) - x (l + 1)‖ ^ 2))) := by
                          ring
    _ =
      (1 / (n + 1 : ℝ)) ^ 2 *
        Finset.sum (Finset.range n) (fun k ↦
          ‖x (k + 1) - x 0‖ ^ 2 - ‖x (k + 1) - x (n + 1)‖ ^ 2) := by
            congr 1
            exact pairwise_shifted_sqdist_gap_eq_endpoint_sum x n
    _ =
      (1 / (n + 1 : ℝ)) ^ 2 *
        Finset.sum (Finset.range n) (fun k ↦
          ‖((T^[k + 1]) x₀ : H) - (x₀ : H)‖ ^ 2 -
            ‖((T^[k + 1]) x₀ : H) - ((T^[n + 1]) x₀ : H)‖ ^ 2) := by
              simp [x]

/-- For a nonexpansive self-map of a convex set with a fixed point, the residual `T xₙ - xₙ`
of its Cesàro orbit averages tends to zero in norm. -/
theorem LipschitzWith.cesaroIterates_residual_tendsto_zero
    (hD_convex : Convex ℝ D) {T : D → D} (hT : LipschitzWith 1 T)
    (hFix : (Function.fixedPoints T).Nonempty) (x₀ : D) :
    Tendsto
      (fun n ↦
        (T ⟨cesaroIterates T x₀ n, cesaroIterates_mem hD_convex T x₀ n⟩ : H) -
          cesaroIterates T x₀ n)
      atTop (𝓝 (0 : H)) := by
  let x : ℕ → H := fun n ↦ ((T^[n]) x₀ : H)
  let z : ℕ → H := fun n ↦
    (1 / (n + 1 : ℝ)) • Finset.sum (Finset.range (n + 1)) (fun k ↦ x (k + 1))
  let C : Set H := Subtype.val '' Function.fixedPoints T
  let defect : ℕ → H := fun n ↦
    (T ⟨cesaroIterates T x₀ n, cesaroIterates_mem hD_convex T x₀ n⟩ : H) - z n
  have hquasi : IsQuasinonexpansiveOn (fun y : D ↦ (T y : H)) := by
    apply isQuasinonexpansiveOn_iff.mpr
    intro y₁ y₂ hy₂
    -- A nonexpansive self-map decreases distances to each of its fixed points.
    have hy : ‖(T y₁ : H) - (T y₂ : H)‖ ≤ ‖(y₁ : H) - y₂‖ := by
      simpa [Subtype.dist_eq, dist_eq_norm, one_mul] using hT.dist_le_mul y₁ y₂
    have hy' : ‖(T y₁ : H) - y₂‖ ≤ ‖(y₁ : H) - y₂‖ := by
      simpa [hy₂] using hy
    exact hy'
  have hfejer : IsFejerMonotoneWithRespectTo x C := by
    simpa [C, x] using IsQuasinonexpansiveOn.fejerMonotone_iterate T hquasi x₀
  have hC_nonempty : C.Nonempty := by
    rcases hFix with ⟨p, hp⟩
    exact ⟨p, ⟨p, hp, rfl⟩⟩
  let M : ℝ := 2 * Metric.infDist (x₀ : H) C
  have hM_nonneg : 0 ≤ M := by
    dsimp [M]
    nlinarith [Metric.infDist_nonneg (x := (x₀ : H)) (s := C)]
  have hendpoint_bound : ∀ m, ‖x m - (x₀ : H)‖ ≤ M := by
    intro m
    -- Fejér monotonicity bounds the displacement from the initial point.
    simpa [x, C, M, dist_eq_norm, Nat.zero_add] using
      hfejer.dist_le_two_mul_infDist hC_nonempty m 0
  have hendpoint_sq_bound : ∀ m, ‖x m - (x₀ : H)‖ ^ 2 ≤ M ^ 2 := by
    intro m
    exact (sq_le_sq₀ (norm_nonneg _) hM_nonneg).2 (hendpoint_bound m)
  have hinv_tendsto : Tendsto (fun n : ℕ ↦ 1 / (n + 1 : ℝ)) atTop (𝓝 0) := by
    have hshift : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)) atTop atTop := by
      exact tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
    -- The reciprocal tail `1 / (n + 1)` tends to `0`.
    simpa [Function.comp_def, one_div] using (tendsto_inv_atTop_zero.comp hshift)
  have hdefect_sq_le : ∀ n, ‖defect n‖ ^ 2 ≤ M ^ 2 * (1 / (n + 1 : ℝ)) := by
    intro n
    have hsq :=
      sq_norm_T_cesaroIterates_sub_shifted_average_le hD_convex hT x₀ n
    have hdrop :
        Finset.sum (Finset.range n) (fun k ↦
            ‖x (k + 1) - (x₀ : H)‖ ^ 2 - ‖x (k + 1) - x (n + 1)‖ ^ 2) ≤
          Finset.sum (Finset.range n) (fun k ↦ ‖x (k + 1) - (x₀ : H)‖ ^ 2) := by
      -- Drop the nonnegative second term in each summand.
      refine Finset.sum_le_sum ?_
      intro k hk
      have hnonneg : 0 ≤ ‖x (k + 1) - x (n + 1)‖ ^ 2 := sq_nonneg _
      linarith
    have hsum_le :
        Finset.sum (Finset.range n) (fun k ↦ ‖x (k + 1) - (x₀ : H)‖ ^ 2) ≤
          (n + 1 : ℝ) * M ^ 2 := by
      calc
        Finset.sum (Finset.range n) (fun k ↦ ‖x (k + 1) - (x₀ : H)‖ ^ 2)
            ≤ Finset.sum (Finset.range n) (fun _ ↦ M ^ 2) := by
                refine Finset.sum_le_sum ?_
                intro k hk
                exact hendpoint_sq_bound (k + 1)
        _ = (n : ℝ) * M ^ 2 := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (n + 1 : ℝ) * M ^ 2 := by
              have hcast : (n : ℝ) ≤ n + 1 := by
                exact_mod_cast (Nat.le_succ n)
              gcongr
    have hcoeff_nonneg : 0 ≤ (1 / (n + 1 : ℝ)) ^ 2 := sq_nonneg _
    calc
      ‖defect n‖ ^ 2
          ≤ (1 / (n + 1 : ℝ)) ^ 2 *
              Finset.sum (Finset.range n) (fun k ↦
                ‖x (k + 1) - (x₀ : H)‖ ^ 2 - ‖x (k + 1) - x (n + 1)‖ ^ 2) := by
                simpa [defect, z, x] using hsq
      _ ≤ (1 / (n + 1 : ℝ)) ^ 2 *
            Finset.sum (Finset.range n) (fun k ↦ ‖x (k + 1) - (x₀ : H)‖ ^ 2) := by
              gcongr
      _ ≤ (1 / (n + 1 : ℝ)) ^ 2 * ((n + 1 : ℝ) * M ^ 2) := by
            gcongr
      _ = M ^ 2 * (1 / (n + 1 : ℝ)) := by
            have hnp1 : (n + 1 : ℝ) ≠ 0 := by
              exact_mod_cast (Nat.succ_ne_zero n)
            field_simp [pow_two, hnp1]
  have hdefect_sq_tendsto :
      Tendsto (fun n ↦ ‖defect n‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    have hupper :
        Tendsto (fun n : ℕ ↦ M ^ 2 * (1 / (n + 1 : ℝ))) atTop (𝓝 (0 : ℝ)) := by
      simpa [mul_comm] using hinv_tendsto.mul_const (M ^ 2)
    -- The squared Baillon defect is squeezed by the reciprocal rate.
    exact squeeze_zero (fun n ↦ sq_nonneg ‖defect n‖) hdefect_sq_le hupper
  have hdefect_norm_tendsto :
      Tendsto (fun n ↦ ‖defect n‖) atTop (𝓝 (0 : ℝ)) := by
    -- Passing through `Real.sqrt` converts the squared-norm convergence into norm convergence.
    have hsqrt :
        Tendsto (fun n ↦ Real.sqrt (‖defect n‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) := by
      exact Real.continuous_sqrt.continuousAt.tendsto.comp hdefect_sq_tendsto
    simpa [Real.sqrt_zero, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using hsqrt
  have hdefect_tendsto : Tendsto defect atTop (𝓝 (0 : H)) := by
    -- Vanishing norms are equivalent to strong convergence to zero.
    exact (tendsto_zero_iff_norm_tendsto_zero).mpr hdefect_norm_tendsto
  have hz_sub_eq :
      ∀ n, z n - cesaroIterates T x₀ n =
        (1 / (n + 1 : ℝ)) • (x (n + 1) - (x₀ : H)) := by
    intro n
    -- The shifted and unshifted Cesàro averages differ only by the two orbit endpoints.
    simpa [z, x] using shifted_cesaroIterates_sub_eq_endpoint_difference (T := T) x₀ n
  have hz_norm_le : ∀ n, ‖z n - cesaroIterates T x₀ n‖ ≤ M * (1 / (n + 1 : ℝ)) := by
    intro n
    rw [hz_sub_eq n, norm_smul, Real.norm_of_nonneg (by positivity)]
    -- The endpoint estimate from Fejér monotonicity controls the whole shifted-average error.
    have hcoeff_nonneg : 0 ≤ 1 / (n + 1 : ℝ) := by
      positivity
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      mul_le_mul_of_nonneg_left (hendpoint_bound (n + 1)) hcoeff_nonneg
  have hz_norm_tendsto :
      Tendsto (fun n ↦ ‖z n - cesaroIterates T x₀ n‖) atTop (𝓝 (0 : ℝ)) := by
    have hupper :
        Tendsto (fun n : ℕ ↦ M * (1 / (n + 1 : ℝ))) atTop (𝓝 (0 : ℝ)) := by
      simpa [mul_comm] using hinv_tendsto.mul_const M
    -- The shifted-average difference decays at the reciprocal rate.
    exact squeeze_zero (fun n ↦ norm_nonneg _) hz_norm_le hupper
  have hz_tendsto :
      Tendsto (fun n ↦ z n - cesaroIterates T x₀ n) atTop (𝓝 (0 : H)) := by
    exact (tendsto_zero_iff_norm_tendsto_zero).mpr hz_norm_tendsto
  have hsum :
      Tendsto (fun n ↦ defect n + (z n - cesaroIterates T x₀ n)) atTop (𝓝 (0 : H)) := by
    simpa using hdefect_tendsto.add hz_tendsto
  -- Split `T x_n - x_n` through the shifted Cesàro average and add the two vanishing pieces.
  convert hsum using 1 with n
  dsimp [defect]
  abel_nf

/-- Every weak subsequential limit of the Cesàro orbit averages of a nonexpansive self-map of a
closed convex set with a fixed point belongs to the ambient image of the fixed-point set. -/
private theorem weak_cluster_point_mem_fixedPoints_image_of_cesaroIterates
    (hD_closed : IsClosed D) (hD_convex : Convex ℝ D) {T : D → D} (hT : LipschitzWith 1 T)
    (hFix : (Function.fixedPoints T).Nonempty) (x₀ : D) {z : H}
    (hz :
      HasSubsequenceTendstoTo (fun n ↦ toWeakSpace ℝ H (cesaroIterates T x₀ n))
        (toWeakSpace ℝ H z)) :
    z ∈ Subtype.val '' Function.fixedPoints T := by
  rcases hz.exists_subseq_tendsto with ⟨φ, hφ, hφz⟩
  have hzD : z ∈ D :=
    hD_closed.mem_of_tendsto_weakly hD_convex
      (fun n ↦ cesaroIterates_mem hD_convex T x₀ (φ n)) hφz
  let zD : D := ⟨z, hzD⟩
  have hres_sub :
      Tendsto
        (fun n ↦
          cesaroIterates T x₀ (φ n) -
            (T ⟨cesaroIterates T x₀ (φ n), cesaroIterates_mem hD_convex T x₀ (φ n)⟩ : H))
        atTop (𝓝 (0 : H)) := by
    -- Residual decay persists after passage to the convergent subsequence.
    simpa only [Function.comp_def, neg_sub, neg_zero] using
      ((LipschitzWith.cesaroIterates_residual_tendsto_zero hD_convex hT hFix x₀).comp
        hφ.tendsto_atTop).neg
  let xSeq : ℕ → D := fun n ↦
    ⟨cesaroIterates T x₀ (φ n), cesaroIterates_mem hD_convex T x₀ (φ n)⟩
  have hT_coe : LipschitzWith 1 (fun y : D ↦ (T y : H)) := by
    simpa only [one_mul, Function.comp_def] using (LipschitzWith.subtype_val D).comp hT
  -- Demiclosedness turns the weak limit of approximate fixed points into an actual fixed point.
  have hz_fixed : (T zD : H) = (zD : H) :=
    hT_coe.fixedPoint_of_weak_tendsto_of_residual_tendsto_zero
      (xₙ := xSeq) (x := zD) hφz hres_sub
  refine ⟨zD, ?_, rfl⟩
  rw [Function.mem_fixedPoints_iff]
  exact Subtype.ext hz_fixed

/-- The Cesàro averages of any Picard orbit of a nonexpansive self-map of a closed convex
subset of a real Hilbert space converge weakly to a fixed point, provided a fixed point exists. -/
theorem LipschitzWith.exists_weak_tendsto_cesaroIterates
    (hD_closed : IsClosed D) (hD_convex : Convex ℝ D) {T : D → D} (hT : LipschitzWith 1 T)
    (hFix : (Function.fixedPoints T).Nonempty) (x₀ : D) :
    ∃ z ∈ Function.fixedPoints T,
      Tendsto (fun n ↦ toWeakSpace ℝ H (cesaroIterates T x₀ n)) atTop
        (𝓝 (toWeakSpace ℝ H (z : H))) := by
  let y : ℕ → H := fun n ↦ ((T^[n]) x₀ : H)
  let α : ℕ → ℕ → ℝ := fun n _ ↦ 1 / (n + 1 : ℝ)
  have hquasi : IsQuasinonexpansiveOn (fun x : D ↦ (T x : H)) := by
    apply isQuasinonexpansiveOn_iff.mpr
    intro x y hy
    -- A `1`-Lipschitz self-map is quasinonexpansive against each fixed point.
    have hxy : ‖(T x : H) - (T y : H)‖ ≤ ‖(x : H) - y‖ := by
      simpa [Subtype.dist_eq, dist_eq_norm, one_mul] using hT.dist_le_mul x y
    have hxy' : ‖(T x : H) - y‖ ≤ ‖(x : H) - y‖ := by
      simpa [hy] using hxy
    exact hxy'
  have hfejer :
      IsFejerMonotoneWithRespectTo y (Subtype.val '' Function.fixedPoints T) := by
    simpa [y] using IsQuasinonexpansiveOn.fejerMonotone_iterate T hquasi x₀
  have hqfejer : QuasiFejerMonotone (Subtype.val '' Function.fixedPoints T) y :=
    FejerMonotone.quasiFejerMonotone hfejer
  have hFix_image : (Subtype.val '' Function.fixedPoints T).Nonempty := by
    rcases hFix with ⟨z, hz⟩
    exact ⟨z, ⟨z, hz, rfl⟩⟩
  have hα_nonneg : ∀ n k, k ≤ n → 0 ≤ α n k := by
    intro n k hkn
    positivity
  have hα_sum : ∀ n, Finset.sum (Finset.range (n + 1)) (fun k ↦ α n k) = 1 := by
    intro n
    have hnp1 : (n + 1 : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.succ_ne_zero n)
    rw [show (fun k ↦ α n k) = fun _ ↦ (1 / (n + 1 : ℝ)) by
      funext k
      simp [α]]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    field_simp [hnp1]
  have hα_tendsto : ∀ k, Tendsto (fun n ↦ α n k) atTop (𝓝 0) := by
    intro k
    have hshift : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)) atTop atTop := by
      exact tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
    -- Each fixed coefficient column is the reciprocal tail `1 / (n + 1)`.
    simpa [α, Function.comp_def, one_div] using (tendsto_inv_atTop_zero.comp hshift)
  have hcluster :
      ∀ z : H,
        HasSubsequenceTendstoTo
            (fun n ↦
              toWeakSpace ℝ H
                (Finset.sum (Finset.range (n + 1)) (fun k ↦ α n k • y k)))
            (toWeakSpace ℝ H z) →
          z ∈ Subtype.val '' Function.fixedPoints T := by
    intro z hz
    -- Every weak subsequential limit is a fixed point by residual decay and demiclosedness.
    have hz' :
        HasSubsequenceTendstoTo (fun n ↦ toWeakSpace ℝ H (cesaroIterates T x₀ n))
          (toWeakSpace ℝ H z) := by
      simpa [α, y, cesaroIterates, Finset.smul_sum] using hz
    exact
      weak_cluster_point_mem_fixedPoints_image_of_cesaroIterates
        hD_closed hD_convex hT hFix x₀ hz'
  -- Apply weighted quasi-Fejér convergence with uniform weights.
  rcases
      QuasiFejerMonotone.exists_tendsto_weakly_weightedAverages
        (C := Subtype.val '' Function.fixedPoints T) (y := y) (α := α)
        hFix_image hqfejer hα_nonneg hα_sum hα_tendsto hcluster with
    ⟨z, hz, hweak⟩
  rcases hz with ⟨zD, hzD, rfl⟩
  refine ⟨zD, hzD, ?_⟩
  simpa [α, y, cesaroIterates, Finset.smul_sum] using hweak

end
