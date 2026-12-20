/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.UncapacitatedFacilityLocation.Relaxation
public import ReasLib.Optimization.Algorithms.Subgradient.ProjectedRetraction

/-!
# Projected ascent for the facility opening relaxation

An ascent trajectory uses optimal assignment dual multipliers at each opening
vector to obtain a supergradient of the concave opening value. The next
iterate is a Euclidean projection of the current point plus the scaled
supergradient onto the opening domain. With a projection operator that
agrees with these updates, the trajectory is a projected subgradient
trajectory for the negated opening value.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014), Section 8.5.
-/

@[expose] public section

open scoped BigOperators

open ReasLib.Analysis.Convex ReasLib.Optimization.Subgradient

noncomputable section

namespace UncapacitatedFacilityLocation.Relaxation

variable {m n : ℕ}

/-- `x_next` is a Euclidean projection of `w` onto the opening domain `S` when it belongs to `S`
and minimizes the Euclidean distance `coordDist` to `w` among all points of `S`. -/
def IsOpeningProjection
    (x_next w : Fin n → ℝ) : Prop :=
  x_next ∈ openingDomain ∧
    ∀ y : Fin n → ℝ, y ∈ openingDomain →
      coordDist w x_next ≤ coordDist w y

/-- A Euclidean projection onto the opening domain lies in the opening domain. -/
theorem IsOpeningProjection.mem
    {x_next w : Fin n → ℝ}
    (hproj : IsOpeningProjection x_next w) :
    x_next ∈ openingDomain :=
  hproj.1

/-- The projected subgradient target `x + α g` built from the dual subgradient
`g_j = ∑_i u_ij - f_j`. -/
def ascentTarget
    (f : Fin n → ℝ)
    (x : Fin n → ℝ)
    (u : Fin m → Fin n → ℝ)
    (α : ℝ) : Fin n → ℝ :=
  fun j ↦ x j + α * dualSlope f u j

/-- Evaluating the projected-subgradient target at coordinate `j` expands to
`x_j + α (∑_i u_ij - f_j)`. -/
theorem ascentTarget_apply
    (f : Fin n → ℝ)
    (x : Fin n → ℝ)
    (u : Fin m → Fin n → ℝ)
    (α : ℝ)
    (j : Fin n) :
    ascentTarget f x u α j =
      x j + α * dualSlope f u j :=
  rfl

/-- A projected ascent trajectory starts in the opening domain. At every stage the multipliers
are optimal and the successor is a Euclidean projection of the current iterate plus the step
size times the dual slope. -/
def IsProjectedAscent
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ)
    (α : ℕ → ℝ)
    (x : ℕ → Fin n → ℝ)
    (u : ℕ → Fin m → Fin n → ℝ)
    (v : ℕ → Fin m → ℝ) : Prop :=
  x 0 ∈ openingDomain ∧
    ∀ t : ℕ,
      IsDualOptimal c f (x t) (u t) (v t) ∧
        IsOpeningProjection (x (t + 1)) (ascentTarget f (x t) (u t) (α t))

/-- The initial point of a projected ascent trajectory lies in the opening domain. -/
theorem IsProjectedAscent.initial_mem
    {c : Fin m → Fin n → ℝ}
    {f : Fin n → ℝ}
    {α : ℕ → ℝ}
    {x : ℕ → Fin n → ℝ}
    {u : ℕ → Fin m → Fin n → ℝ}
    {v : ℕ → Fin m → ℝ}
    (hseq : IsProjectedAscent c f α x u v) : x 0 ∈ openingDomain :=
  hseq.1

/-- At each stage of a projected ascent trajectory, the multipliers are dual-optimal and the
successor is a nearest point in the opening domain to the ascent target. -/
theorem IsProjectedAscent.step
    {c : Fin m → Fin n → ℝ}
    {f : Fin n → ℝ}
    {α : ℕ → ℝ}
    {x : ℕ → Fin n → ℝ}
    {u : ℕ → Fin m → Fin n → ℝ}
    {v : ℕ → Fin m → ℝ}
    (hseq : IsProjectedAscent c f α x u v) (t : ℕ) :
    IsDualOptimal c f (x t) (u t) (v t) ∧
      IsOpeningProjection (x (t + 1)) (ascentTarget f (x t) (u t) (α t)) :=
  hseq.2 t

/-- Unfolding `IsProjectedAscent` recovers the initial
feasibility condition together with the stagewise optimal-dual and projection clauses. -/
theorem isProjectedAscent_iff
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ)
    (α : ℕ → ℝ)
    (x : ℕ → Fin n → ℝ)
    (u : ℕ → Fin m → Fin n → ℝ)
    (v : ℕ → Fin m → ℝ) :
    IsProjectedAscent c f α x u v ↔
      x 0 ∈ openingDomain ∧
        ∀ t : ℕ,
          IsDualOptimal c f (x t) (u t) (v t) ∧
            IsOpeningProjection
              (x (t + 1))
              (ascentTarget f (x t) (u t) (α t)) :=
  Iff.rfl

/-- The initial iterate of a projected subgradient-ascent sequence lies in the opening domain. -/
theorem IsProjectedAscent.zero_mem
    {c : Fin m → Fin n → ℝ}
    {f : Fin n → ℝ}
    {α : ℕ → ℝ}
    {x : ℕ → Fin n → ℝ}
    {u : ℕ → Fin m → Fin n → ℝ}
    {v : ℕ → Fin m → ℝ}
    (hseq : IsProjectedAscent c f α x u v) :
    x 0 ∈ openingDomain :=
  hseq.initial_mem

/-- At each stage, the chosen dual multipliers are optimal for the current iterate. -/
theorem IsProjectedAscent.isDualOptimal
    {c : Fin m → Fin n → ℝ}
    {f : Fin n → ℝ}
    {α : ℕ → ℝ}
    {x : ℕ → Fin n → ℝ}
    {u : ℕ → Fin m → Fin n → ℝ}
    {v : ℕ → Fin m → ℝ}
    (hseq : IsProjectedAscent c f α x u v)
    (t : ℕ) :
    IsDualOptimal c f (x t) (u t) (v t) :=
  (hseq.step t).1

/-- At each stage, the next iterate is a Euclidean projection of the projected-subgradient target
back onto the opening domain. -/
theorem IsProjectedAscent.isOpeningProjection
    {c : Fin m → Fin n → ℝ}
    {f : Fin n → ℝ}
    {α : ℕ → ℝ}
    {x : ℕ → Fin n → ℝ}
    {u : ℕ → Fin m → Fin n → ℝ}
    {v : ℕ → Fin m → ℝ}
    (hseq : IsProjectedAscent c f α x u v)
    (t : ℕ) :
    IsOpeningProjection
      (x (t + 1))
      (ascentTarget f (x t) (u t) (α t)) :=
  (hseq.step t).2

/-- Every iterate after the initial point lies in the opening domain. -/
theorem IsProjectedAscent.succ_mem
    {c : Fin m → Fin n → ℝ}
    {f : Fin n → ℝ}
    {α : ℕ → ℝ}
    {x : ℕ → Fin n → ℝ}
    {u : ℕ → Fin m → Fin n → ℝ}
    {v : ℕ → Fin m → ℝ}
    (hseq : IsProjectedAscent c f α x u v)
    (t : ℕ) :
    x (t + 1) ∈ openingDomain :=
  (hseq.isOpeningProjection t).mem

/-- Every iterate of a projected subgradient-ascent sequence lies in the opening domain `S`. -/
theorem IsProjectedAscent.mem
    {c : Fin m → Fin n → ℝ}
    {f : Fin n → ℝ}
    {α : ℕ → ℝ}
    {x : ℕ → Fin n → ℝ}
    {u : ℕ → Fin m → Fin n → ℝ}
    {v : ℕ → Fin m → ℝ}
    (hseq : IsProjectedAscent c f α x u v) :
    ∀ t : ℕ, x t ∈ openingDomain
  | 0 => hseq.zero_mem
  | t + 1 => hseq.succ_mem t

/-- At every stage of a projected ascent trajectory, the dual slope `gᵗ_j = ∑_i uᵗ_ij - f_j`
is a supergradient of the opening value at `xᵗ`. -/
theorem IsProjectedAscent.dualSlope_is_supergradient
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ)
    (α : ℕ → ℝ)
    (x : ℕ → Fin n → ℝ)
    (u : ℕ → Fin m → Fin n → ℝ)
    (v : ℕ → Fin m → ℝ)
    (hseq :
      IsProjectedAscent c f α x u v) :
    ∀ t : ℕ,
      is_supergradient_on
        (openingValue c f)
        openingDomain
        (x t)
        (dualSlope f (u t)) := by
  intro t
  exact UncapacitatedFacilityLocation.Relaxation.dualSlope_is_supergradient c f
    (hseq.mem t) (hseq.isDualOptimal t)

/-- If a supplied projection agrees with the ascent updates, the same iterates form a projected
subgradient trajectory for the negated opening value with negated dual slopes. -/
theorem IsProjectedAscent.toProjectedTrajectory
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ)
    (proj : ProjectionOnto openingDomain)
    (α : ℕ → ℝ)
    (x : ℕ → Fin n → ℝ)
    (u : ℕ → Fin m → Fin n → ℝ)
    (v : ℕ → Fin m → ℝ)
    (hseq : IsProjectedAscent c f α x u v)
    (hproj :
      ∀ t : ℕ,
        proj.toFun (ascentTarget f (x t) (u t) (α t)) =
          x (t + 1)) :
    IsProjectedTrajectory
      (fun x' ↦ -(openingValue c f x'))
      openingDomain
      proj
      α
      x
      (fun t ↦ -dualSlope f (u t)) := by
  -- Translate the ascent sequence to a trajectory for the negated objective.
  refine ⟨hseq.zero_mem, ?_⟩
  intro t
  refine ⟨?_, ?_⟩
  · -- The ascent subgradient becomes a subgradient of the negated objective after sign conversion.
    exact IsProjectedAscent.dualSlope_is_supergradient
      c f α x u v hseq t
  · -- The projected-subgradient update is exactly the source target after rewriting the sign.
    calc
      x (t + 1) =
          proj.toFun (ascentTarget f (x t) (u t) (α t)) := by
        symm
        exact hproj t
      _ =
          projectedStep proj
            (x t)
            (-dualSlope f (u t))
            (α t) := by
              rw [projectedStep]
              congr 1
              funext j
              simp [ascentTarget, sub_eq_add_neg]

end UncapacitatedFacilityLocation.Relaxation
