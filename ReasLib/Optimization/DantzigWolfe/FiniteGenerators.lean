/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.BinaryWeights
public import ReasLib.Optimization.LagrangianRelaxation
public import ReasLib.Optimization.MixedInteger
public import ReasLib.Optimization.Optimality.OptimalValue

/-!
# Dantzig–Wolfe decomposition with finite generators

A master coefficient pair represents a point by a convex combination of point
generators plus a nonnegative combination of ray generators. The continuous
master imposes the linking inequalities on this projected point. When the
generators describe the convex hull of the base set exactly, the master value
equals the extended-real optimal value of the convex-hull relaxation.

The integral reformulation adds coordinatewise integrality of the projected
point to the continuous master constraints.
-/

@[expose] public section

open scoped BigOperators IntegerVectorNotation Matrix

namespace DantzigWolfe

variable {m p K H : ℕ}

/-- The point represented by the Dantzig–Wolfe coefficients is the sum of the weighted
point generators and the weighted ray generators. -/
def point
    (v : Fin K → Fin p → ℝ)
    (r : Fin H → Fin p → ℝ)
    (lam : Fin K → ℝ)
    (mu : Fin H → ℝ) : Fin p → ℝ :=
  (∑ k, lam k • v k) + ∑ h, mu h • r h

/-- A Dantzig–Wolfe coefficient pair has nonnegative point weights summing to one and
nonnegative ray multipliers. -/
def IsCoefficientPair
    (lam : Fin K → ℝ)
    (mu : Fin H → ℝ) : Prop :=
  (∑ k, lam k) = 1 ∧
    (∀ k, 0 ≤ lam k) ∧
    ∀ h, 0 ≤ mu h

/-- The coefficient conditions are normalization of the point weights and nonnegativity
of both the point weights and the ray multipliers. -/
theorem isCoefficientPair_iff
    (lam : Fin K → ℝ)
    (mu : Fin H → ℝ) :
    IsCoefficientPair lam mu ↔
      (∑ k, lam k) = 1 ∧
        (∀ k, 0 ≤ lam k) ∧
        ∀ h, 0 ≤ mu h :=
  Iff.rfl

/-- Normalized binary point weights and zero ray weights form an admissible
Dantzig–Wolfe coefficient pair. -/
theorem isCoefficientPair_of_binaryWeights
    {K H : ℕ} {lam : Fin K → ℝ} {mu : Fin H → ℝ}
    (hbin : IsBinaryWeights lam)
    (hmu : ∀ h, mu h = 0) :
    DantzigWolfe.IsCoefficientPair lam mu := by
  rcases hbin with ⟨hsum, h01⟩
  refine ⟨hsum, ?_, ?_⟩
  · intro k
    rcases h01 k with hzero | hone <;> linarith
  · intro h
    simp [hmu h]

/-- With normalized binary point weights and zero ray weights, the Dantzig–Wolfe point
is one of the point generators. -/
theorem point_eq_generator_of_binaryWeights
    (v : Fin K → Fin p → ℝ)
    (r : Fin H → Fin p → ℝ)
    {lam : Fin K → ℝ}
    {mu : Fin H → ℝ}
    (hbin : IsBinaryWeights lam)
    (hmu : ∀ h, mu h = 0) :
    ∃ k, DantzigWolfe.point v r lam mu = v k := by
  rcases IsBinaryWeights.exists_sum_smul_eq v hbin with ⟨k, hk⟩
  -- The ray part disappears because all ray coefficients are zero.
  have hsumMuZero : ∑ h, mu h • r h = 0 := by
    refine Finset.sum_eq_zero ?_
    intro h hh
    simp [hmu h]
  refine ⟨k, ?_⟩
  -- After removing the ray contribution, the Dantzig-Wolfe point is the selected generator.
  calc
    DantzigWolfe.point v r lam mu = (∑ j, lam j • v j) + ∑ h, mu h • r h := rfl
    _ = (∑ j, lam j • v j) + 0 := by rw [hsumMuZero]
    _ = ∑ j, lam j • v j := by simp
    _ = v k := hk

/-- An exact Dantzig–Wolfe decomposition means that membership in `convexHull ℝ Q` is
equivalent to representation by the point and ray generators with admissible coefficients. -/
def HasDecomposition
    (Q : Set (Fin p → ℝ))
    (v : Fin K → Fin p → ℝ)
    (r : Fin H → Fin p → ℝ) : Prop :=
  ∀ x : Fin p → ℝ,
    x ∈ convexHull ℝ Q ↔
      ∃ lam : Fin K → ℝ,
        ∃ mu : Fin H → ℝ,
          x = point v r lam mu ∧
            IsCoefficientPair lam mu

/-- The exact decomposition condition characterizes each point of the convex hull by the
existence of admissible point weights and ray multipliers representing it. -/
theorem hasDecomposition_iff
    (Q : Set (Fin p → ℝ))
    (v : Fin K → Fin p → ℝ)
    (r : Fin H → Fin p → ℝ) :
    HasDecomposition Q v r ↔
      ∀ x : Fin p → ℝ,
        x ∈ convexHull ℝ Q ↔
          ∃ lam : Fin K → ℝ,
            ∃ mu : Fin H → ℝ,
              x = point v r lam mu ∧
                IsCoefficientPair lam mu :=
  Iff.rfl

/-- The continuous Dantzig–Wolfe master feasible set consists of admissible coefficient
pairs whose projected point satisfies the linking inequalities. -/
def relaxationFeasibleSet
    (A1 : Matrix (Fin m) (Fin p) ℝ)
    (b1 : Fin m → ℝ)
    (v : Fin K → Fin p → ℝ)
    (r : Fin H → Fin p → ℝ) : Set ((Fin K → ℝ) × (Fin H → ℝ)) :=
  {y : (Fin K → ℝ) × (Fin H → ℝ) |
    A1 *ᵥ point v r y.1 y.2 ≤ b1 ∧
      IsCoefficientPair y.1 y.2}

/-- Relaxation feasibility is equivalent to the linking inequalities on the projected
point and the Dantzig–Wolfe coefficient conditions. -/
theorem mem_relaxationFeasibleSet_iff
    (A1 : Matrix (Fin m) (Fin p) ℝ)
    (b1 : Fin m → ℝ)
    (v : Fin K → Fin p → ℝ)
    (r : Fin H → Fin p → ℝ)
    (y : (Fin K → ℝ) × (Fin H → ℝ)) :
    y ∈ relaxationFeasibleSet A1 b1 v r ↔
      A1 *ᵥ point v r y.1 y.2 ≤ b1 ∧
        IsCoefficientPair y.1 y.2 :=
  Iff.rfl

/-- The Dantzig–Wolfe relaxation value is the supremum of the projected linear objective
over feasible coefficient pairs in `EReal`. The value is `⊥` for an empty feasible set
and `⊤` for an objective unbounded above on that set. -/
noncomputable def relaxationValue
    (A1 : Matrix (Fin m) (Fin p) ℝ)
    (b1 : Fin m → ℝ)
    (c : Fin p → ℝ)
    (v : Fin K → Fin p → ℝ)
    (r : Fin H → Fin p → ℝ) : EReal :=
  optimalValue (fun y : (Fin K → ℝ) × (Fin H → ℝ) ↦ c ⬝ᵥ point v r y.1 y.2)
    (relaxationFeasibleSet A1 b1 v r)

/-- The relaxation value is the supremum of the lifted dot products of the objective
vector with the feasible projected points. -/
theorem relaxationValue_eq_sSup
    (A1 : Matrix (Fin m) (Fin p) ℝ)
    (b1 : Fin m → ℝ)
    (c : Fin p → ℝ)
    (v : Fin K → Fin p → ℝ)
    (r : Fin H → Fin p → ℝ) :
    relaxationValue A1 b1 c v r =
      sSup
        ((fun y : (Fin K → ℝ) × (Fin H → ℝ) ↦
            ((c ⬝ᵥ point v r y.1 y.2 : ℝ) : EReal)) ''
          relaxationFeasibleSet A1 b1 v r) :=
  optimalValue_eq_sSup _ _

/-- If the point and ray generators represent exactly the convex hull of the base set,
the Dantzig–Wolfe relaxation has the same extended-real value as the integer program
with its base set replaced by that convex hull. -/
theorem relaxationValue_eq_integerProgramValue_convexHull
    (A1 : Matrix (Fin m) (Fin p) ℝ)
    (b1 : Fin m → ℝ)
    (c : Fin p → ℝ)
    (Q : Set (Fin p → ℝ))
    (v : Fin K → Fin p → ℝ)
    (r : Fin H → Fin p → ℝ)
    (hdecomp : HasDecomposition Q v r) :
    relaxationValue A1 b1 c v r =
      integer_program_value A1 b1 c (convexHull ℝ Q) := by
  have hobjectiveImage :
      (fun y : (Fin K → ℝ) × (Fin H → ℝ) ↦
        ((c ⬝ᵥ point v r y.1 y.2 : ℝ) : EReal)) ''
          relaxationFeasibleSet A1 b1 v r =
        (fun x : Fin p → ℝ ↦ ((c ⬝ᵥ x : ℝ) : EReal)) ''
          LagrangianRelaxation.convexHullFeasibleSet A1 b1 Q := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨point v r y.1 y.2, ?_, rfl⟩
      rw [LagrangianRelaxation.mem_convexHullFeasibleSet_iff]
      constructor
      · -- The decomposition witnesses place each master-feasible point in `convexHull ℝ Q`.
        exact (hdecomp (point v r y.1 y.2)).2 ⟨y.1, y.2, rfl, hy.2⟩
      · -- The master inequality is already one half of relaxation feasibility.
        exact hy.1
    · rintro ⟨x, hx, rfl⟩
      rw [LagrangianRelaxation.mem_convexHullFeasibleSet_iff] at hx
      rcases (hdecomp x).1 hx.1 with ⟨lam, mu, rfl, hcoeff⟩
      refine ⟨(lam, mu), ?_, rfl⟩
      -- Repackage the convex-hull witness as a feasible Dantzig-Wolfe coefficient pair.
      rw [mem_relaxationFeasibleSet_iff]
      exact ⟨hx.2, hcoeff⟩
  -- The two values are supremums of the same objective image set.
  rw [relaxationValue_eq_sSup, integer_program_value_eq_sSup]
  rw [hobjectiveImage]

/-- The Dantzig–Wolfe reformulation restricts the continuous master to coefficient pairs
whose projected point is integral in every coordinate. -/
def reformulationFeasibleSet
    (A1 : Matrix (Fin m) (Fin p) ℝ)
    (b1 : Fin m → ℝ)
    (v : Fin K → Fin p → ℝ)
    (r : Fin H → Fin p → ℝ) : Set ((Fin K → ℝ) × (Fin H → ℝ)) :=
  relaxationFeasibleSet A1 b1 v r ∩
    {y : (Fin K → ℝ) × (Fin H → ℝ) |
      point v r y.1 y.2 ∈ ℤ^p}

/-- Reformulation feasibility is equivalent to the linking inequalities, the coefficient
conditions, and coordinatewise integrality of the projected point. -/
theorem mem_reformulationFeasibleSet_iff
    (A1 : Matrix (Fin m) (Fin p) ℝ)
    (b1 : Fin m → ℝ)
    (v : Fin K → Fin p → ℝ)
    (r : Fin H → Fin p → ℝ)
    (y : (Fin K → ℝ) × (Fin H → ℝ)) :
    y ∈ reformulationFeasibleSet A1 b1 v r ↔
      A1 *ᵥ point v r y.1 y.2 ≤ b1 ∧
        IsCoefficientPair y.1 y.2 ∧
        point v r y.1 y.2 ∈ ℤ^p := by
  constructor
  · intro hy
    exact ⟨hy.1.1, hy.1.2, hy.2⟩
  · rintro ⟨hineq, hcoeff, hint⟩
    exact ⟨⟨hineq, hcoeff⟩, hint⟩

/-- The reformulation is feasible at a coefficient pair exactly when the pair is feasible
for the continuous master and its projected point lies in the integer lattice. -/
theorem mem_reformulationFeasibleSet_iff_relaxation
    (A1 : Matrix (Fin m) (Fin p) ℝ)
    (b1 : Fin m → ℝ)
    (v : Fin K → Fin p → ℝ)
    (r : Fin H → Fin p → ℝ)
    (y : (Fin K → ℝ) × (Fin H → ℝ)) :
    y ∈ reformulationFeasibleSet A1 b1 v r ↔
      y ∈ relaxationFeasibleSet A1 b1 v r ∧
        point v r y.1 y.2 ∈ ℤ^p :=
  Iff.rfl

end DantzigWolfe
