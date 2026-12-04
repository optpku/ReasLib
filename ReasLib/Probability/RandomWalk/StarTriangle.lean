module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@cdaedff51aa8473d10341ae5afb27386db4d11c1:ReasBook/Books/ProbabilityTheory_Klenke_2020/README.md (formalization contributor).
-/

public import ReasLib.Probability.RandomWalk.Dirichlet
public import Mathlib.Basic.ENNReal.Inv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The star-triangle transformation

A three-legged star with branch conductances `c i` reduces to a triangle
with edge conductance `c i * c j / ∑ k, c k` between distinct terminals.
For fixed terminal voltages, the star's center takes their
conductance-weighted average.

The weighted variance identity equates the Dirichlet energy of the star
at this center voltage with the energy of the reduced triangle. When all
branch conductances vanish, both energies are zero.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 19.
-/

public section

open scoped BigOperators ENNReal

noncomputable section

namespace ProbabilityTheory.StarTriangle

/-- The total conductance of the three star edges. -/
def totalConductance (c : Fin 3 → NNReal) : NNReal :=
  ∑ i : Fin 3, c i

/-- The conductance-weighted center value used in the star-triangle transformation. When
`0 < totalConductance c`, this is the unique harmonic potential at the center. When
the total conductance vanishes, the defining weighted sum is `0`, so this value is `0`. -/
def centerPotential (c : Fin 3 → NNReal) (v : Fin 3 → ℝ) : ℝ :=
  (∑ i : Fin 3, (c i : ℝ) * v i) / totalConductance c

/-- The boundary triangle of a star with branch conductances `c` has zero diagonal and
off-diagonal conductance `c i * c j / totalConductance c`. -/
def reducedConductance (c : Fin 3 → NNReal) : Fin 3 → Fin 3 → ℝ≥0∞ :=
  fun i j ↦
    if i = j then 0
    else ((c i * c j / totalConductance c : NNReal) : ℝ≥0∞)

/-- If the total conductance vanishes, then every branch conductance vanishes. -/
private theorem starTriangleConductance_eq_zero_of_total_eq_zero
    (c : Fin 3 → NNReal) (hS : totalConductance c = 0) (i : Fin 3) :
    c i = 0 := by
  -- A sum of nonnegative `NNReal` terms can vanish only if each term is zero.
  have hsum : ∑ j ∈ (Finset.univ : Finset (Fin 3)), c j = 0 := by
    simpa [totalConductance] using hS
  exact
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ zero_le)).1 hsum i (by simp)

/-- Off the diagonal, the triangle edge conductance is `c i * c j / (∑ k, c k)`. -/
theorem reducedConductance_apply_of_ne
    (c : Fin 3 → NNReal) {i j : Fin 3} (hij : i ≠ j) :
    reducedConductance c i j =
      c i * c j / totalConductance c := by
  by_cases hS : totalConductance c = 0
  · -- In the degenerate zero-total case, every branch conductance vanishes, so both sides are `0`.
    have hci := starTriangleConductance_eq_zero_of_total_eq_zero c hS i
    have hcj := starTriangleConductance_eq_zero_of_total_eq_zero c hS j
    simp [reducedConductance, hij, hS, hci, hcj]
  · -- Away from the degenerate case, `NNReal` and `ENNReal` division agree after coercion.
    simp [reducedConductance, hij, hS, ENNReal.coe_div]

/-- A vertex of the three-legged star is its center or one of its three boundary vertices. -/
private inductive StarTriangleVertex
  | center
  | boundary (i : Fin 3)
  deriving DecidableEq, Fintype

/-- Each center-boundary pair has conductance `c i` in both directions. All other pairs
have zero conductance. -/
private def starConductance (c : Fin 3 → NNReal) : StarTriangleVertex → StarTriangleVertex → ℝ≥0∞
  | .center, .boundary i => c i
  | .boundary i, .center => c i
  | _, _ => 0

/-- The potential takes value `u` at the center and `v i` at boundary vertex `i`. -/
private def starPotential (u : ℝ) (v : Fin 3 → ℝ) : StarTriangleVertex → ℝ
  | .center => u
  | .boundary i => v i

/-- The center corresponds to `none` and boundary vertex `i` corresponds to `some i`. -/
private def starTriangleVertexEquiv : StarTriangleVertex ≃ Option (Fin 3) where
  toFun
    | .center => none
    | .boundary i => some i
  invFun
    | none => .center
    | some i => .boundary i
  left_inv := by
    intro x
    cases x <;> rfl
  right_inv := by
    intro x
    cases x <;> rfl

/-- Summing over the star vertices splits into the center term and the
three boundary terms. -/
private theorem sum_starTriangleVertex {α : Type*} [AddCommMonoid α]
    (f : StarTriangleVertex → α) :
    (∑ x : StarTriangleVertex, f x) = f .center + ∑ i : Fin 3, f (.boundary i) := by
  -- Transport the finite sum to `Option (Fin 3)` so the center and boundary contributions
  -- separate cleanly.
  have hsum :
      ∑ x : StarTriangleVertex, f x =
        ∑ o : Option (Fin 3), f (starTriangleVertexEquiv.symm o) := by
    refine
      Fintype.sum_equiv starTriangleVertexEquiv
        (fun x : StarTriangleVertex ↦ f x)
        (fun o : Option (Fin 3) ↦ f (starTriangleVertexEquiv.symm o)) ?_
    intro x
    exact congrArg f (starTriangleVertexEquiv.symm_apply_apply x).symm
  calc
    ∑ x : StarTriangleVertex, f x
        = ∑ o : Option (Fin 3), f (starTriangleVertexEquiv.symm o) := hsum
    _ = f (starTriangleVertexEquiv.symm none) +
          ∑ i : Fin 3, f (starTriangleVertexEquiv.symm (some i)) := by
            rw [Fintype.sum_option]
    _ = f .center + ∑ i : Fin 3, f (.boundary i) := by
          simp [starTriangleVertexEquiv]

/-- The Dirichlet energy of the star network with center potential `u` and boundary potential
`v`. -/
def starEnergy (c : Fin 3 → NNReal) (u : ℝ) (v : Fin 3 → ℝ) : ℝ :=
  Dirichlet.energy (starConductance c) (starPotential u v)

/-- The Dirichlet energy of the triangle obtained from the star by the star-triangle
transformation. -/
def reducedEnergy (c : Fin 3 → NNReal) (v : Fin 3 → ℝ) : ℝ :=
  Dirichlet.energy (reducedConductance c) v

/-- The unordered-pair normal form of the triangle energy. -/
private def starTrianglePairwiseEnergy (c : Fin 3 → NNReal) (v : Fin 3 → ℝ) : ℝ :=
  ((c 0 * c 1 / totalConductance c : NNReal) : ℝ) * (v 0 - v 1) ^ (2 : ℕ) +
    ((c 0 * c 2 / totalConductance c : NNReal) : ℝ) * (v 0 - v 2) ^ (2 : ℕ) +
      ((c 1 * c 2 / totalConductance c : NNReal) : ℝ) * (v 1 - v 2) ^ (2 : ℕ)

/-- The center row of the star energy is exactly the weighted sum of
the three boundary edge terms. -/
private theorem starEnergyRow_center
    (c : Fin 3 → NNReal) (u : ℝ) (v : Fin 3 → ℝ) :
    ∑ y : StarTriangleVertex,
      (starConductance c .center y).toReal *
        (starPotential u v .center - starPotential u v y) ^ (2 : ℕ) =
      ∑ i : Fin 3, (c i : ℝ) * (u - v i) ^ (2 : ℕ) := by
  -- The center-to-center term vanishes, and the three boundary terms are exactly the star edges.
  rw [sum_starTriangleVertex]
  simp [starConductance, starPotential]

/-- Each boundary row of the star energy contains only the edge back
to the center. -/
private theorem starEnergyRow_boundary
    (c : Fin 3 → NNReal) (u : ℝ) (v : Fin 3 → ℝ) (i : Fin 3) :
    ∑ y : StarTriangleVertex,
      (starConductance c (.boundary i) y).toReal *
        (starPotential u v (.boundary i) - starPotential u v y) ^ (2 : ℕ) =
      (c i : ℝ) * (u - v i) ^ (2 : ℕ) := by
  -- Only the boundary-to-center term survives, and squaring removes the sign change.
  by_cases hci : c i = 0
  · rw [sum_starTriangleVertex]
    simp [starConductance, starPotential, hci]
  · rw [sum_starTriangleVertex]
    simp [starConductance, starPotential, hci]
    ring_nf

/-- The star boundary energy is the weighted sum of the three squared
boundary differences from the center. -/
theorem starEnergy_eq_sum
    (c : Fin 3 → NNReal) (u : ℝ) (v : Fin 3 → ℝ) :
    starEnergy c u v =
      ∑ i : Fin 3, (c i : ℝ) * (u - v i) ^ (2 : ℕ) := by
  -- Expand the Dirichlet energy and split the outer sum into the center row and the three
  -- boundary rows.
  rw [starEnergy, Dirichlet.energy_eq_sum, sum_starTriangleVertex]
  rw [starEnergyRow_center]
  simp_rw [starEnergyRow_boundary]
  ring

/-- The triangle boundary energy is the sum of its three unordered
edge contributions. -/
private theorem triangleNetworkBoundaryEnergy_eq_pairwise
    (c : Fin 3 → NNReal) (v : Fin 3 → ℝ) :
    reducedEnergy c v = starTrianglePairwiseEnergy c v := by
  -- Expand the ordered double sum over `Fin 3` and discard the diagonal zero-conductance terms.
  rw [reducedEnergy, Dirichlet.energy_eq_sum, starTrianglePairwiseEnergy]
  simp only [Fin.sum_univ_three]
  simp [reducedConductance, pow_two]
  ring_nf

/-- The weighted center value is the explicit three-point weighted
average. -/
private theorem starTriangleCenterPotential_eq_coordinates
    (c : Fin 3 → NNReal) (v : Fin 3 → ℝ) :
    centerPotential c v =
      ((c 0 : ℝ) * v 0 + (c 1 : ℝ) * v 1 + (c 2 : ℝ) * v 2) /
        ((c 0 : ℝ) + (c 1 : ℝ) + (c 2 : ℝ)) := by
  -- Expand the numerator and denominator sums over the three boundary vertices.
  rw [centerPotential, totalConductance, NNReal.coe_sum]
  rw [Fin.sum_univ_three, Fin.sum_univ_three]

/-- The pairwise triangle energy is the explicit three-edge quadratic
form in the boundary values. -/
private theorem starTrianglePairwiseEnergy_eq_coordinates
    (c : Fin 3 → NNReal) (v : Fin 3 → ℝ) :
    starTrianglePairwiseEnergy c v =
      ((c 0 : ℝ) * (c 1 : ℝ) / ((c 0 : ℝ) + (c 1 : ℝ) + (c 2 : ℝ))) *
          (v 0 - v 1) ^ (2 : ℕ) +
        ((c 0 : ℝ) * (c 2 : ℝ) / ((c 0 : ℝ) + (c 1 : ℝ) + (c 2 : ℝ))) *
          (v 0 - v 2) ^ (2 : ℕ) +
          ((c 1 : ℝ) * (c 2 : ℝ) / ((c 0 : ℝ) + (c 1 : ℝ) + (c 2 : ℝ))) *
            (v 1 - v 2) ^ (2 : ℕ) := by
  -- Convert the `NNReal` coefficients and the total conductance into their explicit real forms.
  simp [starTrianglePairwiseEnergy, totalConductance, Fin.sum_univ_three,
    NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div]

/-- The weighted variance around the weighted average is the centered
second-moment formula for three coordinates. -/
private theorem weightedVarianceCoordinates_eq_centeredSquares
    (a b d x y z : ℝ) (hS : a + b + d ≠ 0) :
    a * (((a * x + b * y + d * z) / (a + b + d) - x) ^ (2 : ℕ)) +
        b * (((a * x + b * y + d * z) / (a + b + d) - y) ^ (2 : ℕ)) +
          d * (((a * x + b * y + d * z) / (a + b + d) - z) ^ (2 : ℕ)) =
      (a * x ^ (2 : ℕ) + b * y ^ (2 : ℕ) + d * z ^ (2 : ℕ)) -
        (a * x + b * y + d * z) ^ (2 : ℕ) / (a + b + d) := by
  -- Clear the common denominator and reduce the goal to a polynomial identity.
  field_simp [pow_two, hS]
  ring

/-- The pairwise quadratic form is the same centered second-moment
expression. -/
private theorem pairwiseCoordinates_eq_centeredSquares
    (a b d x y z : ℝ) (hS : a + b + d ≠ 0) :
      (a * b / (a + b + d)) * (x - y) ^ (2 : ℕ) +
        (a * d / (a + b + d)) * (x - z) ^ (2 : ℕ) +
          (b * d / (a + b + d)) * (y - z) ^ (2 : ℕ) =
      (a * x ^ (2 : ℕ) + b * y ^ (2 : ℕ) + d * z ^ (2 : ℕ)) -
        (a * x + b * y + d * z) ^ (2 : ℕ) / (a + b + d) := by
  -- Clear the common denominator and reduce the goal to a polynomial identity.
  field_simp [pow_two, hS]
  ring

/-- The weighted variance identity for three real coordinates equals
the corresponding pairwise quadratic form. -/
private theorem weightedVarianceCoordinates_eq_pairwise
    (a b d x y z : ℝ) (hS : a + b + d ≠ 0) :
    a * (((a * x + b * y + d * z) / (a + b + d) - x) ^ (2 : ℕ)) +
        b * (((a * x + b * y + d * z) / (a + b + d) - y) ^ (2 : ℕ)) +
          d * (((a * x + b * y + d * z) / (a + b + d) - z) ^ (2 : ℕ)) =
      (a * b / (a + b + d)) * (x - y) ^ (2 : ℕ) +
        (a * d / (a + b + d)) * (x - z) ^ (2 : ℕ) +
          (b * d / (a + b + d)) * (y - z) ^ (2 : ℕ) := by
  -- Compare the two normal forms through the shared centered second-moment expression.
  calc
    a * (((a * x + b * y + d * z) / (a + b + d) - x) ^ (2 : ℕ)) +
        b * (((a * x + b * y + d * z) / (a + b + d) - y) ^ (2 : ℕ)) +
          d * (((a * x + b * y + d * z) / (a + b + d) - z) ^ (2 : ℕ))
        =
          (a * x ^ (2 : ℕ) + b * y ^ (2 : ℕ) + d * z ^ (2 : ℕ)) -
            (a * x + b * y + d * z) ^ (2 : ℕ) / (a + b + d) := by
              exact weightedVarianceCoordinates_eq_centeredSquares a b d x y z hS
    _ =
          (a * b / (a + b + d)) * (x - y) ^ (2 : ℕ) +
            (a * d / (a + b + d)) * (x - z) ^ (2 : ℕ) +
              (b * d / (a + b + d)) * (y - z) ^ (2 : ℕ) := by
                exact (pairwiseCoordinates_eq_centeredSquares a b d x y z hS).symm

/-- At nonzero total conductance, the weighted variance at the
harmonic center equals the pairwise triangle quadratic form. -/
private theorem weightedVariance_fin3_eq_pairwise
    (c : Fin 3 → NNReal) (v : Fin 3 → ℝ) (hS : totalConductance c ≠ 0) :
    (∑ i : Fin 3, (c i : ℝ) * (centerPotential c v - v i) ^ (2 : ℕ)) =
      starTrianglePairwiseEnergy c v := by
  have hSreal : (c 0 : ℝ) + (c 1 : ℝ) + (c 2 : ℝ) ≠ 0 := by
    -- The explicit real denominator vanishes exactly when the total `NNReal` conductance does.
    intro hzero
    apply hS
    apply NNReal.coe_injective
    simpa [totalConductance, Fin.sum_univ_three, NNReal.coe_add] using hzero
  -- Rewrite both network energies to their explicit three-coordinate forms.
  rw [Fin.sum_univ_three, starTriangleCenterPotential_eq_coordinates,
    starTrianglePairwiseEnergy_eq_coordinates]
  -- The explicit coordinate identity is exactly the weighted-variance to pairwise bridge.
  simpa using
    (weightedVarianceCoordinates_eq_pairwise
      (a := (c 0 : ℝ)) (b := (c 1 : ℝ)) (d := (c 2 : ℝ))
      (x := v 0) (y := v 1) (z := v 2) hSreal)

-- Proof sketch: if `totalConductance c = 0`, then every branch conductance vanishes,
-- so both Dirichlet energies are `0`. Otherwise substitute the weighted center value
-- `centerPotential c v = (∑ i, c i * v i) / (∑ i, c i)` into the star energy,
-- expand the square, and simplify the resulting quadratic form. The coefficients match the
-- triangle energy defined by the equivalent conductance family
-- `reducedConductance c`.
/-- Evaluating the three-legged star with conductances `c` at the center potential
`centerPotential c v` gives the same boundary Dirichlet energy as the triangle with edge
conductances `c i * c j / (∑ k, c k)`. At positive total conductance the center value is
the unique harmonic one. At zero total conductance both energies vanish. -/
theorem energy_centerPotential_eq_reducedEnergy
    (c : Fin 3 → NNReal) (v : Fin 3 → ℝ) :
    starEnergy c (centerPotential c v) v =
      reducedEnergy c v := by
  by_cases hS0 : totalConductance c = 0
  · -- If every branch conductance vanishes, both boundary energies collapse to zero.
    have hc0 : c 0 = 0 := starTriangleConductance_eq_zero_of_total_eq_zero c hS0 0
    have hc1 : c 1 = 0 := starTriangleConductance_eq_zero_of_total_eq_zero c hS0 1
    have hc2 : c 2 = 0 := starTriangleConductance_eq_zero_of_total_eq_zero c hS0 2
    rw [starEnergy_eq_sum, triangleNetworkBoundaryEnergy_eq_pairwise]
    rw [Fin.sum_univ_three]
    simp [starTrianglePairwiseEnergy, totalConductance, hc0, hc1, hc2]
  · -- For nonzero total conductance, both sides normalize to the same quadratic form.
    rw [starEnergy_eq_sum, triangleNetworkBoundaryEnergy_eq_pairwise]
    exact weightedVariance_fin3_eq_pairwise c v hS0

end ProbabilityTheory.StarTriangle
