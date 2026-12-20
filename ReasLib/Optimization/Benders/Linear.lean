/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.ExtremePoints
public import ReasLib.Analysis.Convex.ExtremeRay
public import ReasLib.Optimization.Benders
public import ReasLib.Analysis.Convex.FinitelyGeneratedCone
public import ReasLib.Analysis.Convex.MatrixPolyhedron
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ReasLib.Analysis.Convex.ExtremeRay.FiniteGeneration
import ReasLib.Analysis.Convex.FiniteCombination
import ReasLib.Analysis.Convex.MatrixPolyhedron.ExtremeGenerators
import ReasLib.Analysis.Convex.MatrixPolyhedron.Vertex
import ReasLib.Geometry.Convex.Cone.Hull
import ReasLib.Optimization.FeasibleRegion
import all ReasLib.Optimization.LinearProgramming
import ReasLib.Optimization.LinearProgramming.Duality
import ReasLib.Set.FunctionLaws

/-!
# Benders cuts for linear subproblems

Fixing the master variable leaves a linear subproblem with residual right-hand
side `b - A x`. Extreme rays of the dual cone give feasibility cuts describing
the projection of the original feasible set onto the master variables. On this
projection, extreme points of the dual polyhedron give optimality cuts describing
the subproblem value.

With representative families of these rays and points, the Benders master and
the original problem have equal values. The feasibility-only reformulation is
also treated.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Sections 8.3 and 8.5.
-/

public section

open scoped Matrix BigOperators

universe u v

variable {m n p : ℕ} {K : Type u} {J : Type v}

/-- The right-hand side `b - A x` that appears after fixing the master variable `x` in the
Benders subproblem. -/
@[expose] def Benders.Affine.residual
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (x : Fin n → ℝ) : Fin m → ℝ :=
  fun i ↦ b i - (A *ᵥ x) i

/-- The coordinate formula for the Benders residual `b - A x`. -/
theorem Benders.Affine.residual_apply
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (x : Fin n → ℝ)
    (i : Fin m) :
    Benders.Affine.residual A b x i = b i - (A *ᵥ x) i := rfl

/-- The dual polyhedron `Q = {v ∈ ℝ^m_+ | v G ≥ h}` of the Benders subproblem. -/
@[expose] def Benders.dualPolyhedron
    (G : Matrix (Fin m) (Fin p) ℝ)
    (h : Fin p → ℝ) : Set (Fin m → ℝ) :=
  {v | 0 ≤ v ∧ h ≤ v ᵥ* G}

/-- Membership in `Benders.dualPolyhedron G h` is exactly the conjunction `v ≥ 0` and
`v ᵥ* G ≥ h`. -/
theorem Benders.mem_dualPolyhedron_iff
    (G : Matrix (Fin m) (Fin p) ℝ)
    (h : Fin p → ℝ)
    (v : Fin m → ℝ) :
    v ∈ Benders.dualPolyhedron G h ↔ 0 ≤ v ∧ h ≤ v ᵥ* G :=
  Iff.rfl

/-- For a nonnegative feasible subproblem vector `y` and a feasible dual vector `v`,
the subproblem objective `h ⬝ᵥ y` is bounded above by `v ⬝ᵥ rhs`. -/
theorem Benders.subproblemObjective_le_dualObjective
    (G : Matrix (Fin m) (Fin n) ℝ)
    (h : Fin n → ℝ)
    (rhs : Fin m → ℝ)
    (v : Fin m → ℝ)
    (y : Fin n → ℝ)
    (hv : v ∈ Benders.dualPolyhedron G h)
    (hy : y ∈ nonnegativePolyhedronLe G rhs) :
    h ⬝ᵥ y ≤ v ⬝ᵥ rhs := by
  -- Compare through `(v ᵥ* G) ⬝ᵥ y`, using nonnegativity on the appropriate side.
  have hv_data := (Benders.mem_dualPolyhedron_iff G h v).1 hv
  have hy_data := mem_nonnegativePolyhedronLe_iff.mp hy
  calc
    h ⬝ᵥ y ≤ (v ᵥ* G) ⬝ᵥ y :=
      dotProduct_le_dotProduct_of_nonneg_right hv_data.2 hy_data.2
    _ = v ⬝ᵥ (G *ᵥ y) := (Matrix.dotProduct_mulVec v G y).symm
    _ ≤ v ⬝ᵥ rhs :=
      dotProduct_le_dotProduct_of_nonneg_left hy_data.1 hv_data.1

/-- The cone `C = {v ∈ ℝ^m_+ | v G ≥ 0}` whose extreme rays define the Benders feasibility cuts. -/
@[expose] def Benders.dualCone
    (G : Matrix (Fin m) (Fin p) ℝ) : Set (Fin m → ℝ) :=
  {v | 0 ≤ v ∧ 0 ≤ v ᵥ* G}

/-- Membership in `Benders.dualCone G` is exactly the conjunction `v ≥ 0` and `v ᵥ* G ≥ 0`. -/
theorem Benders.mem_dualCone_iff
    (G : Matrix (Fin m) (Fin p) ℝ)
    (v : Fin m → ℝ) :
    v ∈ Benders.dualCone G ↔ 0 ≤ v ∧ 0 ≤ v ᵥ* G :=
  Iff.rfl

/-- The `x`-projection of the mixed system `A x + G y ≤ b`, `y ≥ 0`, encoded as existence of a
subproblem solution after fixing `x`. -/
abbrev Benders.Affine.projectionSet
    (A : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin m) (Fin p) ℝ)
    (b : Fin m → ℝ) : Set (Fin n → ℝ) :=
  Benders.projectionSet (Benders.Affine.residual A b) G

/-- Membership in the `x`-projection means that there exists a nonnegative vector `y` satisfying
`G y ≤ b - A x`. -/
theorem Benders.Affine.mem_projectionSet_iff
    (A : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin m) (Fin p) ℝ)
    (b : Fin m → ℝ)
    (x : Fin n → ℝ) :
    x ∈ Benders.Affine.projectionSet A G b ↔
      ∃ y : Fin p → ℝ, y ∈ nonnegativePolyhedronLe G (Benders.Affine.residual A b x) :=
  Benders.mem_projectionSet_iff (Benders.Affine.residual A b) G x

/-- The optimality cuts generated by `u` at a fixed master vector `x`. -/
abbrev Benders.Affine.optimalityCutSet
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (u : K → Fin m → ℝ)
    (x : Fin n → ℝ) : Set ℝ :=
  Benders.optimalityCutSet (Benders.Affine.residual A b) u x

/-- Membership in the Benders optimality-cut set means satisfying every inequality
`η ≤ u^k (b - A x)`. -/
theorem Benders.Affine.mem_optimalityCutSet_iff
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (u : K → Fin m → ℝ)
    (x : Fin n → ℝ)
    (η : ℝ) :
    η ∈ Benders.Affine.optimalityCutSet A b u x ↔
      ∀ k, η ≤ u k ⬝ᵥ Benders.Affine.residual A b x :=
  Benders.mem_optimalityCutSet_iff (Benders.Affine.residual A b) u x η

/-- The supremal `η` allowed by all Benders optimality cuts at `x`. -/
noncomputable abbrev Benders.Affine.optimalityCutValue
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (u : K → Fin m → ℝ)
    (x : Fin n → ℝ) : EReal :=
  Benders.optimalityCutValue (Benders.Affine.residual A b) u x

/-- The feasibility cuts generated by `r` on the master variable `x`. -/
abbrev Benders.Affine.feasibilityCutSet
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (r : J → Fin m → ℝ) : Set (Fin n → ℝ) :=
  Benders.feasibilityCutSet (Benders.Affine.residual A b) r

/-- Membership in the Benders feasibility-cut set means satisfying every inequality
`r^j (b - A x) ≥ 0`. -/
theorem Benders.Affine.mem_feasibilityCutSet_iff
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (r : J → Fin m → ℝ)
    (x : Fin n → ℝ) :
    x ∈ Benders.Affine.feasibilityCutSet A b r ↔
      ∀ j, 0 ≤ r j ⬝ᵥ Benders.Affine.residual A b x :=
  Benders.mem_feasibilityCutSet_iff (Benders.Affine.residual A b) r x

/-- The feasibility-only Benders master region consists of the points in `X` satisfying
the feasibility cuts indexed by `rays`. -/
@[expose] def Benders.Affine.feasibilityMasterSet
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (X : Set (Fin n → ℝ))
    {q : ℕ}
    (rays : Fin q → Fin m → ℝ) : Set (Fin n → ℝ) :=
  X ∩ Benders.Affine.feasibilityCutSet A b rays

/-- Membership in the feasibility-only master region means `x ∈ X` and
`r^j (b - A x) ≥ 0` for every listed ray. -/
theorem Benders.Affine.mem_feasibilityMasterSet_iff
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (X : Set (Fin n → ℝ))
    {q : ℕ}
    (rays : Fin q → Fin m → ℝ)
    (x : Fin n → ℝ) :
    x ∈ Benders.Affine.feasibilityMasterSet A b X rays ↔
      x ∈ X ∧ ∀ j : Fin q, 0 ≤ rays j ⬝ᵥ Benders.Affine.residual A b x := by
  simp only [Benders.Affine.feasibilityMasterSet, Set.mem_inter_iff,
    Benders.Affine.mem_feasibilityCutSet_iff]

/-- The supremum of `c ⬝ᵥ x` over the feasibility-only master region, in `EReal` so that
an empty region has value `⊥` and an unbounded-above objective has value `⊤`. -/
@[expose] noncomputable def Benders.Affine.feasibilityMasterValue
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (X : Set (Fin n → ℝ))
    (c : Fin n → ℝ)
    {q : ℕ}
    (rays : Fin q → Fin m → ℝ) : EReal :=
  optimalValue (fun x ↦ c ⬝ᵥ x) (Benders.Affine.feasibilityMasterSet A b X rays)

/-- The feasible set of the original mixed problem, with master variable restricted to the
set `X`. -/
abbrev Benders.Affine.originalFeasibleSet
    (A : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin m) (Fin p) ℝ)
    (b : Fin m → ℝ)
    (X : Set (Fin n → ℝ)) : Set ((Fin n → ℝ) × (Fin p → ℝ)) :=
  Benders.originalFeasibleSet (Benders.Affine.residual A b) G X

/-- Membership in the original mixed feasible set means `x ∈ X` and `y` solves the Benders
subproblem with right-hand side `b - A x`. -/
theorem Benders.Affine.mem_originalFeasibleSet_iff
    (A : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin m) (Fin p) ℝ)
    (b : Fin m → ℝ)
    (X : Set (Fin n → ℝ))
    (xy : (Fin n → ℝ) × (Fin p → ℝ)) :
    xy ∈ Benders.Affine.originalFeasibleSet A G b X ↔
      xy.1 ∈ X ∧
        xy.2 ∈ nonnegativePolyhedronLe G (Benders.Affine.residual A b xy.1) :=
  Benders.mem_originalFeasibleSet_iff (Benders.Affine.residual A b) G X xy

/-- The extended-real value `z_I` of the original mixed problem, namely the supremum of
`c x + h y` over the feasible pairs `(x, y)`. -/
noncomputable abbrev Benders.Affine.originalValue
    (A : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin m) (Fin p) ℝ)
    (b : Fin m → ℝ)
    (X : Set (Fin n → ℝ))
    (c : Fin n → ℝ)
    (h : Fin p → ℝ) : EReal :=
  Benders.originalValue (Benders.Affine.residual A b) G X (fun x ↦ c ⬝ᵥ x) h

/-- The feasible set of the Benders master reformulation, with optimality cuts indexed by
`K` and feasibility cuts indexed by `J`. -/
abbrev Benders.Affine.masterFeasibleSet
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (X : Set (Fin n → ℝ))
    (u : K → Fin m → ℝ)
    (r : J → Fin m → ℝ) : Set ((Fin n → ℝ) × ℝ) :=
  Benders.masterFeasibleSet (Benders.Affine.residual A b) X u r

/-- Membership in the Benders master feasible set is exactly the conjunction of the master
restriction `x ∈ X`, all optimality cuts, and all feasibility cuts. -/
theorem Benders.Affine.mem_masterFeasibleSet_iff
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (X : Set (Fin n → ℝ))
    (u : K → Fin m → ℝ)
    (r : J → Fin m → ℝ)
    (xη : (Fin n → ℝ) × ℝ) :
    xη ∈ Benders.Affine.masterFeasibleSet A b X u r ↔
      xη.1 ∈ X ∧
        (∀ k, xη.2 ≤ u k ⬝ᵥ Benders.Affine.residual A b xη.1) ∧
        ∀ j, 0 ≤ r j ⬝ᵥ Benders.Affine.residual A b xη.1 :=
  Benders.mem_masterFeasibleSet_iff (Benders.Affine.residual A b) X u r xη

/-- The optimal value of the Benders master reformulation, namely the supremum of
`η + c x` over the master feasible pairs `(x, η)`. -/
noncomputable abbrev Benders.Affine.masterValue
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (X : Set (Fin n → ℝ))
    (u : K → Fin m → ℝ)
    (r : J → Fin m → ℝ)
    (c : Fin n → ℝ) : EReal :=
  Benders.masterValue (Benders.Affine.residual A b) X u r (fun x ↦ c ⬝ᵥ x)

/-- The integer-block coordinates of
`u ᵥ* mixedConstraintMatrix A_I A_C` are exactly `u ᵥ* A_I`. -/
private lemma Benders.vecMul_mixedConstraintMatrix_castAdd
    (A_I : Matrix (Fin m) (Fin p) ℝ)
    (A_C : Matrix (Fin m) (Fin m) ℝ)
    (u : Fin m → ℝ)
    (j : Fin p) :
    (u ᵥ* mixedConstraintMatrix A_I A_C) (Fin.castAdd m j) = (u ᵥ* A_I) j := by
  -- Expand the block matrix by coordinates and read off the left block directly.
  simp [mixedConstraintMatrix, Matrix.vecMul, dotProduct]

/-- The slack-block coordinates of
`u ᵥ* mixedConstraintMatrix A_I A_C` are exactly `u ᵥ* A_C`. -/
private lemma Benders.vecMul_mixedConstraintMatrix_natAdd
    (A_I : Matrix (Fin m) (Fin p) ℝ)
    (A_C : Matrix (Fin m) (Fin m) ℝ)
    (u : Fin m → ℝ)
    (j : Fin m) :
    (u ᵥ* mixedConstraintMatrix A_I A_C) (Fin.natAdd p j) = (u ᵥ* A_C) j := by
  -- Expand the block matrix by coordinates and read off the right block directly.
  simp [mixedConstraintMatrix, Matrix.vecMul, dotProduct]

/-- Raywise bounds propagate to every multiplier in the finitely
generated cone spanned by the listed rays. -/
private lemma Benders.Affine.evaluation_le_of_raywise_le
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    {q : ℕ}
    (rays : Fin q → Fin m → ℝ)
    {x : Fin n → ℝ}
    {u : Fin m → ℝ}
    (hRaywise : ∀ t : Fin q, rays t ⬝ᵥ (A *ᵥ x) ≤ rays t ⬝ᵥ b)
    (hu : u ∈ Conic.finitelyGeneratedCone (R := ℝ) rays) :
    u ⬝ᵥ (A *ᵥ x) ≤ u ⬝ᵥ b := by
  rcases (PointedCone.mem_hull_range_iff_exists_nonneg_sum.mp hu) with ⟨μ, hμ_nonneg, rfl⟩
  -- Expanding the conic combination reduces the claim to summing the listed raywise inequalities.
  calc
    (∑ t : Fin q, μ t • rays t) ⬝ᵥ (A *ᵥ x)
        = ∑ t : Fin q, (μ t • rays t) ⬝ᵥ (A *ᵥ x) := by
            simpa using (sum_dotProduct Finset.univ (fun t : Fin q ↦ μ t • rays t) (A *ᵥ x))
    _ = ∑ t : Fin q, μ t * (rays t ⬝ᵥ (A *ᵥ x)) := by
          simp [smul_eq_mul]
    _ ≤ ∑ t : Fin q, μ t * (rays t ⬝ᵥ b) := by
          refine Finset.sum_le_sum ?_
          intro t ht
          exact mul_le_mul_of_nonneg_left (hRaywise t) (hμ_nonneg t)
    _ = ∑ t : Fin q, (μ t • rays t) ⬝ᵥ b := by
          simp [smul_eq_mul]
    _ = (∑ t : Fin q, μ t • rays t) ⬝ᵥ b := by
          symm
          simpa using (sum_dotProduct Finset.univ (fun t : Fin q ↦ μ t • rays t) b)

/-- The feasible `x`-projection is exactly the family of residual points
that satisfy every inequality coming from the full dual cone `C = {v ≥ 0 | v ᵥ* G ≥ 0}`. -/
lemma Benders.Affine.projectionSet_eq_allDualConeCuts
    (A : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin m) (Fin p) ℝ)
    (b : Fin m → ℝ) :
    Benders.Affine.projectionSet A G b =
      {x : Fin n → ℝ |
        ∀ v : Fin m → ℝ, v ∈ Benders.dualCone G → 0 ≤ v ⬝ᵥ Benders.Affine.residual A b x} := by
  ext x
  constructor
  · intro hx
    rcases (Benders.Affine.mem_projectionSet_iff A G b x).1 hx with ⟨y, hy⟩
    let s : Fin m → ℝ := fun i ↦ Benders.Affine.residual A b x i - (G *ᵥ y) i
    have hs_nonneg : 0 ≤ s := by
      -- The slack variables record the residual inequality gap coordinatewise.
      intro i
      exact sub_nonneg.mpr (hy.1 i)
    have hslack :
        G *ᵥ y + (1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ s = Benders.Affine.residual A b x := by
      -- The chosen slack exactly completes the inequality `G y ≤ b - A x` to equality.
      ext i
      simp [s, Benders.Affine.residual_apply]
    have hx_image :
        x ∈ Prod.fst '' {xz : (Fin n → ℝ) × (Fin (p + m) → ℝ) |
          A *ᵥ xz.1 +
              mixedConstraintMatrix G (1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ xz.2 = b ∧
            0 ≤ xz.2} := by
      -- The original witness `y` together with its slack witness `s` satisfies the nonnegative equality system.
      refine ⟨(x, Fin.append y s), ?_, rfl⟩
      constructor
      · calc
          A *ᵥ x +
              mixedConstraintMatrix G (1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ Fin.append y s
              = A *ᵥ x + (G *ᵥ y + (1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ s) := by
                  simp [mixedConstraintMatrix_mulVec_append]
          _ = A *ᵥ x + Benders.Affine.residual A b x := by rw [hslack]
          _ = b := by
                ext i
                simp [Benders.Affine.residual_apply]
      · -- Nonnegativity of the appended vector is exactly nonnegativity of `y` and `s`.
        intro j
        refine Fin.addCases ?_ ?_ j
        · intro j'
          simpa using hy.2 j'
        · intro i
          simpa [s] using hs_nonneg i
    rw [polyhedron_x_projection_image_eq_forall_nonneg_multipliers
      A
      (mixedConstraintMatrix G (1 : Matrix (Fin m) (Fin m) ℝ))
      b] at hx_image
    intro v hv
    rcases (Benders.mem_dualCone_iff G v).1 hv with ⟨hv_nonneg, hvG_nonneg⟩
    have hv_block :
        0 ≤ v ᵥ* mixedConstraintMatrix G (1 : Matrix (Fin m) (Fin m) ℝ) := by
      -- The block matrix inequality repackages `v ≥ 0` and `v ᵥ* G ≥ 0`.
      intro j
      refine Fin.addCases ?_ ?_ j
      · intro j'
        simpa [Benders.vecMul_mixedConstraintMatrix_castAdd] using hvG_nonneg j'
      · intro i
        simpa [Benders.vecMul_mixedConstraintMatrix_natAdd] using hv_nonneg i
    have hmult : v ⬝ᵥ (A *ᵥ x) ≤ v ⬝ᵥ b := hx_image v hv_block
    -- The multiplier inequality is exactly the nonnegativity of `v (b - A x)`.
    have hnonneg : 0 ≤ v ⬝ᵥ b - v ⬝ᵥ (A *ᵥ x) := sub_nonneg.mpr hmult
    have hresidual :
        v ⬝ᵥ Benders.Affine.residual A b x = v ⬝ᵥ b - v ⬝ᵥ (A *ᵥ x) := by
      calc
        v ⬝ᵥ Benders.Affine.residual A b x = v ⬝ᵥ (fun i ↦ b i - (A *ᵥ x) i) := rfl
        _ = v ⬝ᵥ b - v ⬝ᵥ (A *ᵥ x) := dotProduct_sub v b (A *ᵥ x)
    rw [hresidual]
    exact hnonneg
  · intro hx
    have hx_multipliers :
        x ∈ {x : Fin n → ℝ |
          ∀ u : Fin m → ℝ,
            0 ≤ u ᵥ* mixedConstraintMatrix G (1 : Matrix (Fin m) (Fin m) ℝ) →
              u ⬝ᵥ (A *ᵥ x) ≤ u ⬝ᵥ b} := by
      intro u hu
      have hu_cone : u ∈ Benders.dualCone G := by
        -- Reading the block inequalities back off the slack matrix recovers dual-cone membership.
        refine (Benders.mem_dualCone_iff G u).2 ⟨?_, ?_⟩
        · intro i
          have hui :
              0 ≤ (u ᵥ* mixedConstraintMatrix G (1 : Matrix (Fin m) (Fin m) ℝ))
                (Fin.natAdd p i) := hu (Fin.natAdd p i)
          simpa [Benders.vecMul_mixedConstraintMatrix_natAdd] using hui
        · intro j
          have huj :
              0 ≤ (u ᵥ* mixedConstraintMatrix G (1 : Matrix (Fin m) (Fin m) ℝ))
                (Fin.castAdd m j) := hu (Fin.castAdd m j)
          simpa [Benders.vecMul_mixedConstraintMatrix_castAdd] using huj
      have hu_residual : 0 ≤ u ⬝ᵥ Benders.Affine.residual A b x := hx u hu_cone
      -- Rewrite the residual inequality into the multiplier inequality for the nonnegative equality system.
      have hresidual :
          u ⬝ᵥ Benders.Affine.residual A b x = u ⬝ᵥ b - u ⬝ᵥ (A *ᵥ x) := by
        calc
          u ⬝ᵥ Benders.Affine.residual A b x = u ⬝ᵥ (fun i ↦ b i - (A *ᵥ x) i) := rfl
          _ = u ⬝ᵥ b - u ⬝ᵥ (A *ᵥ x) := dotProduct_sub u b (A *ᵥ x)
      rw [← sub_nonneg, ← hresidual]
      exact hu_residual
    have hx_image :
        x ∈ Prod.fst '' {xz : (Fin n → ℝ) × (Fin (p + m) → ℝ) |
          A *ᵥ xz.1 +
              mixedConstraintMatrix G (1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ xz.2 = b ∧
            0 ≤ xz.2} := by
      -- The multiplier characterization turns the universal multiplier inequalities back into a slack witness.
      rw [polyhedron_x_projection_image_eq_forall_nonneg_multipliers
        A
        (mixedConstraintMatrix G (1 : Matrix (Fin m) (Fin m) ℝ))
        b]
      exact hx_multipliers
    rcases (mem_image_fst_iff).1 hx_image with ⟨z, hz⟩
    let y : Fin p → ℝ := fun j ↦ z (Fin.castAdd m j)
    let s : Fin m → ℝ := fun i ↦ z (Fin.natAdd p i)
    have hz_append : z = Fin.append y s := by
      -- Split the flat slack witness into its `y` and slack blocks.
      ext j
      refine Fin.addCases ?_ ?_ j
      · intro j'
        simp [y]
      · intro i
        simp [s]
    have hz_eq :
        A *ᵥ x +
            mixedConstraintMatrix G (1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ Fin.append y s = b := by
      -- Normalize the flat witness to the canonical appended form.
      simpa [hz_append] using hz.1
    have hs_nonneg : 0 ≤ s := by
      -- The slack block inherits nonnegativity from the appended witness.
      intro i
      simpa [s] using hz.2 (Fin.natAdd p i)
    have hy_nonneg : 0 ≤ y := by
      -- The `y` block inherits nonnegativity from the appended witness.
      intro j
      simpa [y] using hz.2 (Fin.castAdd m j)
    have hslack :
        G *ᵥ y + (1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ s = Benders.Affine.residual A b x := by
      -- Rearranging the slack-system equality recovers the residual equality `G y + s = b - A x`.
      ext i
      have hi := congrFun hz_eq i
      simp [mixedConstraintMatrix_mulVec_append, Benders.Affine.residual_apply] at hi ⊢
      linarith
    refine (Benders.Affine.mem_projectionSet_iff A G b x).2 ?_
    refine ⟨y, (mem_nonnegativePolyhedronLe_iff).2 ?_⟩
    refine ⟨?_, ?_⟩
    · intro i
      have hi : (G *ᵥ y) i + s i = Benders.Affine.residual A b x i := by
        simpa using congrFun hslack i
      have hs0 : 0 ≤ s i := hs_nonneg i
      linarith
    · intro j
      exact hy_nonneg j

/-- Every feasible `x` satisfies the listed feasibility cuts coming from
any representative family of extreme rays of the Benders dual cone. -/
lemma Benders.Affine.projectionSet_subset_feasibilityCutSet_of_extremeRays
    (A : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin m) (Fin p) ℝ)
    (b : Fin m → ℝ)
    {qJ : ℕ}
    (r : Fin qJ → Fin m → ℝ)
    (hrays : IsExtremeRayRepresentativeFamily (Benders.dualCone G) r) :
    Benders.Affine.projectionSet A G b ⊆ Benders.Affine.feasibilityCutSet A b r := by
  intro x hx
  rw [Benders.Affine.mem_feasibilityCutSet_iff]
  have hx_all := (Benders.Affine.projectionSet_eq_allDualConeCuts A G b ▸ hx)
  -- Each listed ray lies in the dual cone, so the universal dual-cone inequalities apply to it.
  intro j
  exact hx_all (r j) ((hrays.1 j).mem)

/-- The row `-e_i` evaluates a vector `u` to `-u_i`. -/
private lemma Benders.negSingleDotProduct_eq_neg
    (u : Fin m → ℝ)
    (i : Fin m) :
    (fun j ↦ -Pi.single i (1 : ℝ) j) ⬝ᵥ u = -u i := by
  -- Only the `i`th coordinate survives in the dot product against the negated singleton row.
  rw [dotProduct, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

/-- The Benders dual cone is closed under nonnegative scaling. -/
lemma Benders.smul_mem_dualCone
    (G : Matrix (Fin m) (Fin p) ℝ)
    {u : Fin m → ℝ}
    (hu : u ∈ Benders.dualCone G)
    {a : ℝ}
    (ha : 0 ≤ a) :
    a • u ∈ Benders.dualCone G := by
  rcases (Benders.mem_dualCone_iff G u).1 hu with ⟨hu_nonneg, hu_dual⟩
  refine (Benders.mem_dualCone_iff G (a • u)).2 ⟨?_, ?_⟩
  · intro i
    simpa [Pi.smul_apply, smul_eq_mul] using mul_nonneg ha (hu_nonneg i)
  · intro j
    have hj : 0 ≤ a * (u ᵥ* G) j := mul_nonneg ha (hu_dual j)
    simpa [Pi.smul_apply, smul_eq_mul, Matrix.smul_vecMul] using hj

/-- The Benders dual cone is closed under addition. -/
lemma Benders.add_mem_dualCone
    (G : Matrix (Fin m) (Fin p) ℝ)
    {u v : Fin m → ℝ}
    (hu : u ∈ Benders.dualCone G)
    (hv : v ∈ Benders.dualCone G) :
    u + v ∈ Benders.dualCone G := by
  rcases (Benders.mem_dualCone_iff G u).1 hu with ⟨hu_nonneg, hu_dual⟩
  rcases (Benders.mem_dualCone_iff G v).1 hv with ⟨hv_nonneg, hv_dual⟩
  refine (Benders.mem_dualCone_iff G (u + v)).2 ⟨?_, ?_⟩
  · intro i
    exact add_nonneg (hu_nonneg i) (hv_nonneg i)
  · intro j
    have hj : 0 ≤ (u ᵥ* G) j + (v ᵥ* G) j := add_nonneg (hu_dual j) (hv_dual j)
    simpa [Matrix.add_vecMul] using hj

/-- The Benders dual cone is polyhedral because it is defined by the
homogeneous inequalities `u ≥ 0` and `u G ≥ 0`. -/
lemma Benders.dualCone_isPolyhedralCone
    (G : Matrix (Fin m) (Fin p) ℝ) :
    is_polyhedral_cone (Benders.dualCone G) := by
  let M : Matrix (Fin (p + m)) (Fin m) ℝ :=
    Matrix.of fun row ↦
      Fin.addCases (fun i j ↦ (-Gᵀ) i j) (fun i : Fin m ↦ -Pi.single i (1 : ℝ)) row
  refine (is_polyhedral_cone_iff).2 ?_
  refine ⟨p + m, M, ?_⟩
  ext u
  constructor
  · intro hu
    rcases (Benders.mem_dualCone_iff G u).1 hu with ⟨hu_nonneg, hu_dual⟩
    intro s
    refine Fin.addCases ?_ ?_ s
    · intro j
      have hj : 0 ≤ (u ᵥ* G) j := hu_dual j
      have hrow :
          (M *ᵥ u) (Fin.castAdd m j) = -((u ᵥ* G) j) := by
        calc
          (M *ᵥ u) (Fin.castAdd m j) = ((-Gᵀ) *ᵥ u) j := by
            simp [M, Matrix.mulVec, Fin.addCases_left]
          _ = -((u ᵥ* G) j) := by
            simpa [Matrix.neg_mulVec, Matrix.mulVec_transpose]
      rw [hrow]
      exact neg_nonpos.mpr hj
    · intro i
      have hrow :
          (M *ᵥ u) (Fin.natAdd p i) = -u i := by
        calc
          (M *ᵥ u) (Fin.natAdd p i)
              = (fun j ↦ -Pi.single i (1 : ℝ) j) ⬝ᵥ u := by
                  simp [M, Matrix.mulVec, Fin.addCases_right]
          _ = -u i := Benders.negSingleDotProduct_eq_neg u i
      rw [hrow]
      exact neg_nonpos.mpr (hu_nonneg i)
  · intro hu
    refine (Benders.mem_dualCone_iff G u).2 ⟨?_, ?_⟩
    · intro i
      have hi : (M *ᵥ u) (Fin.natAdd p i) ≤ 0 := hu (Fin.natAdd p i)
      have hrow :
          (M *ᵥ u) (Fin.natAdd p i) = -u i := by
        calc
          (M *ᵥ u) (Fin.natAdd p i)
              = (fun j ↦ -Pi.single i (1 : ℝ) j) ⬝ᵥ u := by
                  simp [M, Matrix.mulVec, Fin.addCases_right]
          _ = -u i := Benders.negSingleDotProduct_eq_neg u i
      rw [hrow] at hi
      exact neg_nonpos.mp hi
    · intro j
      have hj : (M *ᵥ u) (Fin.castAdd m j) ≤ 0 := hu (Fin.castAdd m j)
      have hrow :
          (M *ᵥ u) (Fin.castAdd m j) = -((u ᵥ* G) j) := by
        calc
          (M *ᵥ u) (Fin.castAdd m j) = ((-Gᵀ) *ᵥ u) j := by
            simp [M, Matrix.mulVec, Fin.addCases_left]
          _ = -((u ᵥ* G) j) := by
            simpa [Matrix.neg_mulVec, Matrix.mulVec_transpose]
      rw [hrow] at hj
      exact neg_nonpos.mp hj

/-- The Benders dual cone inherits a polyhedron presentation from its
homogeneous matrix description. -/
lemma Benders.dualCone_isPolyhedron
    (G : Matrix (Fin m) (Fin p) ℝ) :
    is_polyhedron (Benders.dualCone G) := by
  rcases (is_polyhedral_cone_iff.mp (Benders.dualCone_isPolyhedralCone G)) with ⟨k, A, hA⟩
  exact ⟨k, A, 0, hA⟩

/-- The Benders dual cone is pointed because no nonzero vector can be
both coordinatewise nonnegative and coordinatewise nonpositive. -/
lemma Benders.dualCone_isPointed
    (G : Matrix (Fin m) (Fin p) ℝ) :
    is_pointed ℝ (Benders.dualCone G) := by
  rw [is_pointed_iff_eq_zero_of_mem_linealitySpace]
  intro u hu
  have hzero_mem : (0 : Fin m → ℝ) ∈ Benders.dualCone G := by
    exact (Benders.mem_dualCone_iff G 0).2 (by simp)
  have hu_mem : u ∈ Benders.dualCone G := by
    simpa using (mem_linealitySpace_iff.mp hu) hzero_mem (1 : ℝ)
  have hneg_mem : -u ∈ Benders.dualCone G := by
    simpa using (mem_linealitySpace_iff.mp hu) hzero_mem (-1 : ℝ)
  rcases (Benders.mem_dualCone_iff G u).1 hu_mem with ⟨hu_nonneg, _⟩
  rcases (Benders.mem_dualCone_iff G (-u)).1 hneg_mem with ⟨hneg_nonneg, _⟩
  ext i
  exact le_antisymm (by simpa using hneg_nonneg i) (hu_nonneg i)

/-- The Benders dual cone is its own recession cone because it is a
cone closed under nonnegative scaling and addition. -/
lemma Benders.recessionCone_dualCone
    (G : Matrix (Fin m) (Fin p) ℝ) :
    recessionCone ℝ (Benders.dualCone G) = Benders.dualCone G := by
  ext u
  constructor
  · intro hu
    have hzero_mem : (0 : Fin m → ℝ) ∈ Benders.dualCone G := by
      exact (Benders.mem_dualCone_iff G 0).2 (by simp)
    simpa using (mem_recessionCone_iff.mp hu) hzero_mem 1 zero_le_one
  · intro hu
    rw [mem_recessionCone_iff]
    intro x hx a ha
    exact Benders.add_mem_dualCone G hx (Benders.smul_mem_dualCone G hu ha)

/-- The origin is an extreme point of the Benders dual cone. -/
private lemma Benders.zero_mem_extremePoints_dualCone
    (G : Matrix (Fin m) (Fin p) ℝ) :
    (0 : Fin m → ℝ) ∈ (Benders.dualCone G).extremePoints ℝ := by
  refine (mem_extremePoints_iff_left).2 ?_
  refine ⟨(Benders.mem_dualCone_iff G 0).2 (by simp), ?_⟩
  intro y hy z hz hseg
  rcases mem_openSegment_iff_div.mp hseg with ⟨a, c, ha, hc, hcomb⟩
  let α' : ℝ := a / (a + c)
  let β' : ℝ := c / (a + c)
  have hα_pos : 0 < α' := by
    dsimp [α']
    positivity
  have hβ_pos : 0 < β' := by
    dsimp [β']
    positivity
  have hy_nonneg := (Benders.mem_dualCone_iff G y).1 hy |>.1
  have hz_nonneg := (Benders.mem_dualCone_iff G z).1 hz |>.1
  have hy_zero : y = 0 := by
    ext i
    have hcoord : α' * y i + β' * z i = 0 := by
      have hcoord' := congrArg (fun p : Fin m → ℝ ↦ p i) hcomb
      simpa [α', β', Pi.smul_apply] using hcoord'
    have hαy_nonpos : α' * y i ≤ 0 := by
      nlinarith [hcoord, mul_nonneg hβ_pos.le (hz_nonneg i)]
    have hαy_zero : α' * y i = 0 := by
      exact le_antisymm hαy_nonpos (mul_nonneg hα_pos.le (hy_nonneg i))
    have hyi_zero : y i = 0 := by
      exact (mul_eq_zero.mp hαy_zero).resolve_left hα_pos.ne'
    exact hyi_zero
  have hz_zero : z = 0 := by
    ext i
    have hcoord : α' * y i + β' * z i = 0 := by
      have hcoord' := congrArg (fun p : Fin m → ℝ ↦ p i) hcomb
      simpa [α', β', Pi.smul_apply] using hcoord'
    rw [hy_zero] at hcoord
    have hβz_zero : β' * z i = 0 := by
      simpa using hcoord
    exact (mul_eq_zero.mp hβz_zero).resolve_left hβ_pos.ne'
  simpa [hy_zero, hz_zero]

/-- Every extreme point of the Benders dual cone is the origin. -/
private lemma Benders.extremePoint_eq_zero_of_mem_dualCone
    (G : Matrix (Fin m) (Fin p) ℝ)
    {u : Fin m → ℝ}
    (hu : u ∈ (Benders.dualCone G).extremePoints ℝ) :
    u = 0 := by
  let C := Benders.dualCone G
  have hu_ext := mem_extremePoints_iff_left.mp hu
  have hu_mem : u ∈ C := hu_ext.1
  by_cases huzero : u = 0
  · exact huzero
  have hhalf_mem : ((1 / 2 : ℝ) • u) ∈ C :=
    Benders.smul_mem_dualCone G hu_mem (by positivity)
  have hthreeHalf_mem : ((3 / 2 : ℝ) • u) ∈ C :=
    Benders.smul_mem_dualCone G hu_mem (by positivity)
  have hu_open : u ∈ openSegment ℝ ((1 / 2 : ℝ) • u) ((3 / 2 : ℝ) • u) := by
    rw [mem_openSegment_iff_div]
    refine ⟨(1 : ℝ), (1 : ℝ), by positivity, by positivity, ?_⟩
    ext i
    simp [Pi.smul_apply]
    ring
  have hleft : ((1 / 2 : ℝ) • u) = u :=
    hu_ext.2 ((1 / 2 : ℝ) • u) hhalf_mem ((3 / 2 : ℝ) • u) hthreeHalf_mem hu_open
  have hsmul_zero : (((1 / 2 : ℝ) - 1) • u) = 0 := by
    simpa [sub_smul] using sub_eq_zero.mpr hleft
  rcases smul_eq_zero.mp hsmul_zero with hcoeff | huzero'
  · norm_num at hcoeff
  · exact huzero'

/-- Any extreme ray of the Benders dual cone belongs to the finitely
generated cone of the listed extreme-ray representatives. -/
private lemma Benders.dualConeExtremeRay_mem_listedCone
    (G : Matrix (Fin m) (Fin p) ℝ)
    {qJ : ℕ}
    (r : Fin qJ → Fin m → ℝ)
    (hrays : IsExtremeRayRepresentativeFamily (Benders.dualCone G) r)
    {g : Fin m → ℝ}
    (hg : IsExtremeRayOfPolyhedron (Benders.dualCone G) g) :
    g ∈ Conic.finitelyGeneratedCone (R := ℝ) r := by
  have hg_cone : IsExtremeRayOfCone (Benders.dualCone G) g := by
    rw [← Benders.recessionCone_dualCone G]
    exact (isExtremeRayOfPolyhedron_iff).1 hg
  exact hg_cone.mem_finitelyGeneratedCone_of_representatives r hrays.1 hrays.2.2

/-- Any nonnegative combination of extreme rays of the Benders dual cone
lies in the finitely generated cone of the listed representatives. -/
private lemma Benders.dualConeExtremeRayCombination_mem_listedCone
    (G : Matrix (Fin m) (Fin p) ℝ)
    {qJ q' : ℕ}
    (r : Fin qJ → Fin m → ℝ)
    (hrays : IsExtremeRayRepresentativeFamily (Benders.dualCone G) r)
    (s : Fin q' → Fin m → ℝ)
    (hs : ∀ j : Fin q', IsExtremeRayOfPolyhedron (Benders.dualCone G) (s j))
    (coeff : Fin q' → ℝ)
    (hcoeff_nonneg : ∀ j : Fin q', 0 ≤ coeff j) :
    ∑ j, coeff j • s j ∈ Conic.finitelyGeneratedCone (R := ℝ) r := by
  have hsum := Conic.finite_weighted_sum_mem_cone_range s coeff hcoeff_nonneg
  have hle : Set.range s ⊆ (PointedCone.hull ℝ (Set.range r) : Set (Fin m → ℝ)) := by
    rintro _ ⟨j, rfl⟩
    exact Benders.dualConeExtremeRay_mem_listedCone G r hrays (hs j)
  have hsum_eq : (∑ j, coeff j • s j) = fun i ↦ ∑ j, coeff j * s j i := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hsum_eq]
  exact Conic.cone_min (R := ℝ) hle hsum

/-- Every multiplier in the Benders dual cone lies in the finitely
generated cone of the listed extreme rays. -/
lemma Benders.dualCone_mem_listedCone_of_extremeRays
    (G : Matrix (Fin m) (Fin p) ℝ)
    {qJ : ℕ}
    (r : Fin qJ → Fin m → ℝ)
    (hrays : IsExtremeRayRepresentativeFamily (Benders.dualCone G) r) :
    ∀ v : Fin m → ℝ, v ∈ Benders.dualCone G → v ∈ Conic.finitelyGeneratedCone (R := ℝ) r := by
  intro v hv
  have hpolyhedron : is_polyhedron (Benders.dualCone G) := Benders.dualCone_isPolyhedron G
  have hpointed : is_pointed ℝ (Benders.dualCone G) := Benders.dualCone_isPointed G
  have hExtremePoints :
      (Benders.dualCone G).extremePoints ℝ = ({0} : Set (Fin m → ℝ)) := by
    ext u
    constructor
    · intro hu
      simp [Benders.extremePoint_eq_zero_of_mem_dualCone G hu]
    · intro hu
      rcases Set.mem_singleton_iff.mp hu with rfl
      exact Benders.zero_mem_extremePoints_dualCone G
  rcases exists_vertex_part_add_extreme_ray_part_of_mem_polyhedron
      hpolyhedron hpointed hv with
    ⟨vertexPart, rayPart, hvertexPart, hrayPart, hv_split⟩
  have hvertex_zero : vertexPart = 0 := by
    have hvertex_zero_hull :
        vertexPart ∈ convexHull ℝ ({0} : Set (Fin m → ℝ)) := by
      simpa [hExtremePoints] using hvertexPart
    simpa using hvertex_zero_hull
  have hray_cone :
      rayPart ∈ Conic.cone ℝ {g : Fin m → ℝ | IsExtremeRayOfPolyhedron (Benders.dualCone G) g} := by
    exact hrayPart
  rcases Conic.mem_cone_iff.mp hray_cone with ⟨q', s, hs_source, hs_comb⟩
  rcases Conic.isConicCombination_iff.mp hs_comb with ⟨coeff, hcoeff_nonneg, hs_repr⟩
  have hray_listed : rayPart ∈ Conic.finitelyGeneratedCone (R := ℝ) r := by
    rw [hs_repr]
    exact
      Benders.dualConeExtremeRayCombination_mem_listedCone G r hrays s hs_source coeff
        hcoeff_nonneg
  have hv_eq : v = rayPart := by
    simpa [hvertex_zero] using hv_split
  rw [hv_eq]
  exact hray_listed

/-- The Benders projection set is the feasible region defined by the cuts from any
representative family of extreme rays of the dual cone. -/
lemma Benders.Affine.projectionSet_eq_feasibilityCutSet_of_extremeRays
    (A : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin m) (Fin p) ℝ)
    (b : Fin m → ℝ)
    {qJ : ℕ}
    (r : Fin qJ → Fin m → ℝ)
    (hrays : IsExtremeRayRepresentativeFamily (Benders.dualCone G) r) :
    Benders.Affine.projectionSet A G b = Benders.Affine.feasibilityCutSet A b r := by
  refine Set.Subset.antisymm
    (Benders.Affine.projectionSet_subset_feasibilityCutSet_of_extremeRays A G b r hrays) ?_
  intro x hx
  rw [Benders.Affine.projectionSet_eq_allDualConeCuts A G b]
  intro v hv
  have hv_listed :
      v ∈ Conic.finitelyGeneratedCone (R := ℝ) r :=
    Benders.dualCone_mem_listedCone_of_extremeRays G r hrays v hv
  have hraywise :
      ∀ j : Fin qJ, r j ⬝ᵥ (A *ᵥ x) ≤ r j ⬝ᵥ b := by
    intro j
    have hj : 0 ≤ r j ⬝ᵥ Benders.Affine.residual A b x :=
      (Benders.Affine.mem_feasibilityCutSet_iff A b r x).1 hx j
    have hresidual :
        r j ⬝ᵥ Benders.Affine.residual A b x = r j ⬝ᵥ b - r j ⬝ᵥ (A *ᵥ x) := by
      calc
        r j ⬝ᵥ Benders.Affine.residual A b x = r j ⬝ᵥ (fun i ↦ b i - (A *ᵥ x) i) := rfl
        _ = r j ⬝ᵥ b - r j ⬝ᵥ (A *ᵥ x) := dotProduct_sub (r j) b (A *ᵥ x)
    rw [hresidual] at hj
    linarith
  have hmult :
      v ⬝ᵥ (A *ᵥ x) ≤ v ⬝ᵥ b :=
    Benders.Affine.evaluation_le_of_raywise_le A b r hraywise hv_listed
  have hresidual :
      v ⬝ᵥ Benders.Affine.residual A b x = v ⬝ᵥ b - v ⬝ᵥ (A *ᵥ x) := by
    calc
      v ⬝ᵥ Benders.Affine.residual A b x = v ⬝ᵥ (fun i ↦ b i - (A *ᵥ x) i) := rfl
      _ = v ⬝ᵥ b - v ⬝ᵥ (A *ᵥ x) := dotProduct_sub v b (A *ᵥ x)
  rw [hresidual]
  exact sub_nonneg.mpr hmult

/-- A master point admits a feasible subproblem solution if and only if it satisfies all cuts
from the representative family of extreme rays of the dual cone. -/
theorem Benders.Affine.mem_projectionSet_iff_extremeRayCuts
    (A : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin m) (Fin p) ℝ)
    (b : Fin m → ℝ)
    {qJ : ℕ}
    (r : Fin qJ → Fin m → ℝ)
    (hrays : IsExtremeRayRepresentativeFamily (Benders.dualCone G) r)
    (x : Fin n → ℝ) :
    x ∈ Benders.Affine.projectionSet A G b ↔
      ∀ j : Fin qJ, 0 ≤ r j ⬝ᵥ Benders.Affine.residual A b x := by
  -- Rewrite the projection as the cut set, then expose cut membership.
  rw [Benders.Affine.projectionSet_eq_feasibilityCutSet_of_extremeRays A G b r hrays]
  exact Benders.Affine.mem_feasibilityCutSet_iff A b r x

/-- For a representative family of extreme rays of the dual feasibility cone, the points in
`X` admitting a feasible subproblem solution are exactly the feasibility-only master region. -/
theorem Benders.Affine.restrictedProjection_eq_feasibilityMasterSet
    (A : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin m) (Fin p) ℝ)
    (b : Fin m → ℝ)
    (X : Set (Fin n → ℝ))
    {q : ℕ}
    (rays : Fin q → Fin m → ℝ)
    (hrays : IsExtremeRayRepresentativeFamily (Benders.dualCone G) rays) :
    X ∩ Benders.Affine.projectionSet A G b =
      Benders.Affine.feasibilityMasterSet A b X rays :=
  congrArg (fun S ↦ X ∩ S)
    (Benders.Affine.projectionSet_eq_feasibilityCutSet_of_extremeRays A G b rays hrays)

/-- With zero subproblem objective, the mixed problem and its feasibility-only Benders master
problem have equal extended-real values when the cuts come from a representative family of extreme
rays of the dual feasibility cone. -/
theorem Benders.Affine.originalValue_zero_eq_feasibilityMasterValue
    (A : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin m) (Fin p) ℝ)
    (b : Fin m → ℝ)
    (X : Set (Fin n → ℝ))
    (c : Fin n → ℝ)
    {q : ℕ}
    (rays : Fin q → Fin m → ℝ)
    (hrays : IsExtremeRayRepresentativeFamily (Benders.dualCone G) rays) :
    Benders.Affine.originalValue A G b X c 0 =
      Benders.Affine.feasibilityMasterValue A b X c rays := by
  change Benders.originalValue (Benders.Affine.residual A b) G X (fun x ↦ c ⬝ᵥ x) 0 = _
  rw [Benders.originalValue_zero_eq_projectionSupremum]
  change sSup ((fun x ↦ ((c ⬝ᵥ x : ℝ) : EReal)) '' (X ∩ Benders.Affine.projectionSet A G b)) = _
  rw [Benders.Affine.restrictedProjection_eq_feasibilityMasterSet A G b X rays hrays,
    Benders.Affine.feasibilityMasterValue, optimalValue_eq_sSup]

/-- The stacked matrix `[G ; -I]` is the inequality matrix for
the fixed-`x` Benders subproblem. -/
private abbrev Benders.subproblemMatrix
    (G : Matrix (Fin m) (Fin p) ℝ) :
    Matrix (Fin (m + p)) (Fin p) ℝ :=
  (Matrix.fromRows G (-(1 : Matrix (Fin p) (Fin p) ℝ))).submatrix
    finSumFinEquiv.symm (Equiv.refl _)

/-- The stacked right-hand side `(rhs, 0)` of the fixed-`x` Benders
subproblem. -/
private abbrev Benders.subproblemRhs
    (rhs : Fin m → ℝ) :
    Fin (m + p) → ℝ :=
  Sum.elim rhs (fun _ ↦ 0) ∘ finSumFinEquiv.symm

/-- The stacked matrix `[-I ; -Gᵀ]` presents the Benders dual
polyhedron as a standard polyhedron. -/
private abbrev Benders.dualPolyhedronMatrix
    (G : Matrix (Fin m) (Fin p) ℝ) :
    Matrix (Fin (m + p)) (Fin m) ℝ :=
  (Matrix.fromRows (-(1 : Matrix (Fin m) (Fin m) ℝ)) (-Gᵀ)).submatrix
    finSumFinEquiv.symm (Equiv.refl _)

/-- The stacked right-hand side `(0, -h)` of the Benders dual
polyhedron presentation. -/
private abbrev Benders.dualPolyhedronRhs
    (h : Fin p → ℝ) :
    Fin (m + p) → ℝ :=
  Sum.elim (fun _ ↦ 0) (fun j ↦ -h j) ∘ finSumFinEquiv.symm

/-- The stacked primal region `[G ; -I] y ≤ (rhs, 0)` is exactly the
subproblem feasible set `{y | G y ≤ rhs, y ≥ 0}`. -/
private lemma Benders.mem_subproblemPrimalRegion_iff
    (G : Matrix (Fin m) (Fin p) ℝ)
    (rhs : Fin m → ℝ)
    (y : Fin p → ℝ) :
    y ∈ primal_feasible_region (Benders.subproblemMatrix G) (Benders.subproblemRhs (p := p) rhs) ↔
      y ∈ nonnegativePolyhedronLe G rhs := by
  let Araw : Matrix (Fin m ⊕ Fin p) (Fin p) ℝ :=
    Matrix.fromRows G (-(1 : Matrix (Fin p) (Fin p) ℝ))
  have hmul :=
    Matrix.submatrix_mulVec_equiv Araw y finSumFinEquiv.symm (Equiv.refl _)
  rw [mem_primal_feasible_region_iff, mem_nonnegativePolyhedronLe_iff]
  constructor
  · intro hy
    refine ⟨?_, ?_⟩
    · intro i
      -- Read the original `G y ≤ rhs` rows off the stacked system.
      have hrow := hy (finSumFinEquiv (Sum.inl i))
      have hEq :
          (Benders.subproblemMatrix G *ᵥ y) (finSumFinEquiv (Sum.inl i)) =
            (Araw *ᵥ y) (Sum.inl i) := by
        simpa [Benders.subproblemMatrix, Araw] using
          congrFun hmul (finSumFinEquiv (Sum.inl i))
      have hRhs :
          Benders.subproblemRhs (p := p) rhs (finSumFinEquiv (Sum.inl i)) = rhs i := by
        simp [Benders.subproblemRhs]
      rw [hEq, hRhs] at hrow
      simpa [Araw, Matrix.fromRows_mulVec] using hrow
    · intro j
      -- Read the nonnegativity rows `-y ≤ 0` off the stacked system.
      have hrow := hy (finSumFinEquiv (Sum.inr j))
      have hEq :
          (Benders.subproblemMatrix G *ᵥ y) (finSumFinEquiv (Sum.inr j)) =
            (Araw *ᵥ y) (Sum.inr j) := by
        simpa [Benders.subproblemMatrix, Araw] using
          congrFun hmul (finSumFinEquiv (Sum.inr j))
      have hRhs :
          Benders.subproblemRhs (p := p) rhs (finSumFinEquiv (Sum.inr j)) = 0 := by
        simp [Benders.subproblemRhs]
      rw [hEq, hRhs] at hrow
      have hneg : -y j ≤ 0 := by
        simpa [Araw, Matrix.fromRows_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec] using hrow
      exact neg_nonpos.mp hneg
  · rintro ⟨hyG, hyNonneg⟩
    intro row
    -- Evaluate the stacked row through `finSumFinEquiv`, then use the corresponding source row.
    rcases hsplit : finSumFinEquiv.symm row with i | j
    · have hr : row = finSumFinEquiv (Sum.inl i) := by
        simpa [hsplit] using (finSumFinEquiv.apply_symm_apply row).symm
      rw [hr]
      have hEq :
          (Benders.subproblemMatrix G *ᵥ y) (finSumFinEquiv (Sum.inl i)) =
            (Araw *ᵥ y) (Sum.inl i) := by
        simpa [Benders.subproblemMatrix, Araw] using
          congrFun hmul (finSumFinEquiv (Sum.inl i))
      have hRhs :
          Benders.subproblemRhs (p := p) rhs (finSumFinEquiv (Sum.inl i)) = rhs i := by
        simp [Benders.subproblemRhs]
      rw [hEq, hRhs]
      simpa [Araw, Matrix.fromRows_mulVec] using hyG i
    · have hr : row = finSumFinEquiv (Sum.inr j) := by
        simpa [hsplit] using (finSumFinEquiv.apply_symm_apply row).symm
      rw [hr]
      have hEq :
          (Benders.subproblemMatrix G *ᵥ y) (finSumFinEquiv (Sum.inr j)) =
            (Araw *ᵥ y) (Sum.inr j) := by
        simpa [Benders.subproblemMatrix, Araw] using
          congrFun hmul (finSumFinEquiv (Sum.inr j))
      have hRhs :
          Benders.subproblemRhs (p := p) rhs (finSumFinEquiv (Sum.inr j)) = 0 := by
        simp [Benders.subproblemRhs]
      rw [hEq, hRhs]
      have hneg : -y j ≤ 0 := neg_nonpos.mpr (hyNonneg j)
      simpa [Araw, Matrix.fromRows_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec] using hneg

/-- The stacked system `[-I ; -Gᵀ] v ≤ (0, -h)` is exactly the Benders
dual polyhedron `Q = {v ≥ 0 | h ≤ v G}`. -/
private lemma Benders.mem_stackedDualRegion_iff
    (G : Matrix (Fin m) (Fin p) ℝ)
    (h : Fin p → ℝ)
    (v : Fin m → ℝ) :
    v ∈ primal_feasible_region (Benders.dualPolyhedronMatrix G) (Benders.dualPolyhedronRhs (m := m) h) ↔
      v ∈ Benders.dualPolyhedron G h := by
  let Araw : Matrix (Fin m ⊕ Fin p) (Fin m) ℝ :=
    Matrix.fromRows (-(1 : Matrix (Fin m) (Fin m) ℝ)) (-Gᵀ)
  have hmul :=
    Matrix.submatrix_mulVec_equiv Araw v finSumFinEquiv.symm (Equiv.refl _)
  rw [mem_primal_feasible_region_iff, Benders.mem_dualPolyhedron_iff]
  constructor
  · intro hv
    refine ⟨?_, ?_⟩
    · intro i
      -- The first block `-I v ≤ 0` is equivalent to coordinatewise nonnegativity of `v`.
      have hrow := hv (finSumFinEquiv (Sum.inl i))
      have hEq :
          (Benders.dualPolyhedronMatrix G *ᵥ v) (finSumFinEquiv (Sum.inl i)) =
            (Araw *ᵥ v) (Sum.inl i) := by
        simpa [Benders.dualPolyhedronMatrix, Araw] using
          congrFun hmul (finSumFinEquiv (Sum.inl i))
      have hRhs :
          Benders.dualPolyhedronRhs (m := m) h (finSumFinEquiv (Sum.inl i)) = 0 := by
        simp [Benders.dualPolyhedronRhs]
      rw [hEq, hRhs] at hrow
      have hneg : -v i ≤ 0 := by
        simpa [Araw, Matrix.fromRows_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec] using hrow
      exact neg_nonpos.mp hneg
    · intro j
      -- The second block `-Gᵀ v ≤ -h` is equivalent to `h ≤ v G`.
      have hrow := hv (finSumFinEquiv (Sum.inr j))
      have hEq :
          (Benders.dualPolyhedronMatrix G *ᵥ v) (finSumFinEquiv (Sum.inr j)) =
            (Araw *ᵥ v) (Sum.inr j) := by
        simpa [Benders.dualPolyhedronMatrix, Araw] using
          congrFun hmul (finSumFinEquiv (Sum.inr j))
      have hRhs :
          Benders.dualPolyhedronRhs (m := m) h (finSumFinEquiv (Sum.inr j)) = -h j := by
        simp [Benders.dualPolyhedronRhs]
      rw [hEq, hRhs] at hrow
      have hneg : -((v ᵥ* G) j) ≤ -h j := by
        simpa [Araw, Matrix.fromRows_mulVec, Matrix.neg_mulVec, Matrix.mulVec_transpose] using hrow
      linarith
  · rintro ⟨hvNonneg, hvDual⟩ row
    -- Evaluate the stacked row through `finSumFinEquiv`, then use the matching dual condition.
    rcases hsplit : finSumFinEquiv.symm row with i | j
    · have hr : row = finSumFinEquiv (Sum.inl i) := by
        simpa [hsplit] using (finSumFinEquiv.apply_symm_apply row).symm
      rw [hr]
      have hEq :
          (Benders.dualPolyhedronMatrix G *ᵥ v) (finSumFinEquiv (Sum.inl i)) =
            (Araw *ᵥ v) (Sum.inl i) := by
        simpa [Benders.dualPolyhedronMatrix, Araw] using
          congrFun hmul (finSumFinEquiv (Sum.inl i))
      have hRhs :
          Benders.dualPolyhedronRhs (m := m) h (finSumFinEquiv (Sum.inl i)) = 0 := by
        simp [Benders.dualPolyhedronRhs]
      rw [hEq, hRhs]
      have hneg : -v i ≤ 0 := neg_nonpos.mpr (hvNonneg i)
      simpa [Araw, Matrix.fromRows_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec] using hneg
    · have hr : row = finSumFinEquiv (Sum.inr j) := by
        simpa [hsplit] using (finSumFinEquiv.apply_symm_apply row).symm
      rw [hr]
      have hEq :
          (Benders.dualPolyhedronMatrix G *ᵥ v) (finSumFinEquiv (Sum.inr j)) =
            (Araw *ᵥ v) (Sum.inr j) := by
        simpa [Benders.dualPolyhedronMatrix, Araw] using
          congrFun hmul (finSumFinEquiv (Sum.inr j))
      have hRhs :
          Benders.dualPolyhedronRhs (m := m) h (finSumFinEquiv (Sum.inr j)) = -h j := by
        simp [Benders.dualPolyhedronRhs]
      rw [hEq, hRhs]
      have hneg : -((v ᵥ* G) j) ≤ -h j := by
        linarith [hvDual j]
      simpa [Araw, Matrix.fromRows_mulVec, Matrix.neg_mulVec, Matrix.mulVec_transpose] using hneg

/-- The Benders dual polyhedron is exactly the stacked polyhedron
`[-I ; -Gᵀ] v ≤ (0, -h)`. -/
private lemma Benders.dualPolyhedron_eq_stackedRegion
    (G : Matrix (Fin m) (Fin p) ℝ)
    (h : Fin p → ℝ) :
    Benders.dualPolyhedron G h =
      primal_feasible_region (Benders.dualPolyhedronMatrix G) (Benders.dualPolyhedronRhs (m := m) h) := by
  ext v
  simpa using (Benders.mem_stackedDualRegion_iff G h v).symm

/-- The Benders dual polyhedron is polyhedral through its stacked
matrix description. -/
lemma Benders.dualPolyhedron_isPolyhedron
    (G : Matrix (Fin m) (Fin p) ℝ)
    (h : Fin p → ℝ) :
    is_polyhedron (Benders.dualPolyhedron G h) := by
  refine ⟨m + p, Benders.dualPolyhedronMatrix G, Benders.dualPolyhedronRhs (m := m) h, ?_⟩
  exact Benders.dualPolyhedron_eq_stackedRegion G h

/-- Once the Benders dual polyhedron is nonempty, the `-I` block forces
its lineality space to be trivial, so the polyhedron is pointed. -/
lemma Benders.dualPolyhedron_isPointed
    (G : Matrix (Fin m) (Fin p) ℝ)
    (h : Fin p → ℝ)
    (hQ : Set.Nonempty (Benders.dualPolyhedron G h)) :
    is_pointed ℝ (Benders.dualPolyhedron G h) := by
  have hlineality :
      linealitySpace ℝ (primal_feasible_region (Benders.dualPolyhedronMatrix G) (Benders.dualPolyhedronRhs (m := m) h)) =
        {r : Fin m → ℝ | Benders.dualPolyhedronMatrix G *ᵥ r = 0} :=
    linealitySpace_primal_feasible_region_eq_kernel
      (Benders.dualPolyhedronMatrix G)
      (Benders.dualPolyhedronRhs (m := m) h)
      (by simpa [Benders.dualPolyhedron_eq_stackedRegion G h] using hQ)
  rw [is_pointed_iff_eq_zero_of_mem_linealitySpace]
  intro r hr
  have hrKernel : Benders.dualPolyhedronMatrix G *ᵥ r = 0 := by
    simpa [Benders.dualPolyhedron_eq_stackedRegion G h, hlineality] using hr
  let Araw : Matrix (Fin m ⊕ Fin p) (Fin m) ℝ :=
    Matrix.fromRows (-(1 : Matrix (Fin m) (Fin m) ℝ)) (-Gᵀ)
  have hmul :=
    Matrix.submatrix_mulVec_equiv Araw r finSumFinEquiv.symm (Equiv.refl _)
  ext i
  -- The `-I` rows of the kernel equation force each coordinate to vanish.
  have hi :
      -r i = 0 := by
    have hcoord := congrFun hrKernel (finSumFinEquiv (Sum.inl i))
    have hEq :
        (Benders.dualPolyhedronMatrix G *ᵥ r) (finSumFinEquiv (Sum.inl i)) =
          (Araw *ᵥ r) (Sum.inl i) := by
      simpa [Benders.dualPolyhedronMatrix, Araw] using congrFun hmul (finSumFinEquiv (Sum.inl i))
    rw [hEq] at hcoord
    simpa [Araw, Matrix.fromRows_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec] using hcoord
  have hi' : r i = 0 := by linarith
  simpa using hi'

/-- Every extreme ray of the Benders dual polyhedron is a recession
direction of the stacked system, hence lies in the homogeneous cone `C = {v ≥ 0 | v G ≥ 0}`. -/
lemma Benders.mem_dualCone_of_isExtremeRay_dualPolyhedron
    (G : Matrix (Fin m) (Fin p) ℝ)
    (h : Fin p → ℝ)
    (hQ : Set.Nonempty (Benders.dualPolyhedron G h))
    {g : Fin m → ℝ}
    (hg : IsExtremeRayOfPolyhedron (Benders.dualPolyhedron G h) g) :
    g ∈ Benders.dualCone G := by
  have hrec :
      recessionCone ℝ (Benders.dualPolyhedron G h) =
        {r : Fin m → ℝ | Benders.dualPolyhedronMatrix G *ᵥ r ≤ 0} := by
    rw [Benders.dualPolyhedron_eq_stackedRegion G h]
    exact polyhedron_recessionCone_eq_homogeneous_solution_set
      (Benders.dualPolyhedronMatrix G)
      (Benders.dualPolyhedronRhs (m := m) h)
      (by simpa [Benders.dualPolyhedron_eq_stackedRegion G h] using hQ)
  have hgRows : Benders.dualPolyhedronMatrix G *ᵥ g ≤ 0 := by
    simpa [hrec] using (isExtremeRayOfPolyhedron_mem_recessionCone hg)
  let Araw : Matrix (Fin m ⊕ Fin p) (Fin m) ℝ :=
    Matrix.fromRows (-(1 : Matrix (Fin m) (Fin m) ℝ)) (-Gᵀ)
  have hmul :=
    Matrix.submatrix_mulVec_equiv Araw g finSumFinEquiv.symm (Equiv.refl _)
  refine (Benders.mem_dualCone_iff G g).2 ⟨?_, ?_⟩
  · intro i
    -- The homogeneous `-I` rows show that every extreme recession ray is coordinatewise
    -- nonnegative.
    have hrow := hgRows (finSumFinEquiv (Sum.inl i))
    have hneg : -g i ≤ 0 := by
      have hEq :
          (Benders.dualPolyhedronMatrix G *ᵥ g) (finSumFinEquiv (Sum.inl i)) =
            (Araw *ᵥ g) (Sum.inl i) := by
        simpa [Benders.dualPolyhedronMatrix, Araw] using
          congrFun hmul (finSumFinEquiv (Sum.inl i))
      rw [hEq] at hrow
      simpa [Araw, Matrix.fromRows_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec] using hrow
    exact neg_nonpos.mp hneg
  · intro j
    -- The homogeneous `-Gᵀ` rows show that every extreme recession ray satisfies `g G ≥ 0`.
    have hrow := hgRows (finSumFinEquiv (Sum.inr j))
    have hneg : -((g ᵥ* G) j) ≤ 0 := by
      have hEq :
          (Benders.dualPolyhedronMatrix G *ᵥ g) (finSumFinEquiv (Sum.inr j)) =
            (Araw *ᵥ g) (Sum.inr j) := by
        simpa [Benders.dualPolyhedronMatrix, Araw] using
          congrFun hmul (finSumFinEquiv (Sum.inr j))
      rw [hEq] at hrow
      simpa [Araw, Matrix.fromRows_mulVec, Matrix.neg_mulVec, Matrix.mulVec_transpose] using hrow
    exact neg_nonpos.mp hneg

/-- The real dual-objective image for the stacked subproblem is
exactly the image of the Benders dual polyhedron under `v ↦ v ⬝ᵥ rhs`. -/
private lemma Benders.stackedDualObjectiveValues_eq_dualPolyhedronImage
    (G : Matrix (Fin m) (Fin p) ℝ)
    (h : Fin p → ℝ)
    (rhs : Fin m → ℝ) :
    dual_objective_values (Benders.subproblemMatrix G) (Benders.subproblemRhs (p := p) rhs) h =
      (fun v : Fin m → ℝ ↦ v ⬝ᵥ rhs) '' Benders.dualPolyhedron G h := by
  let stackedA := Benders.subproblemMatrix G
  let stackedb : Fin (m + p) → ℝ := Benders.subproblemRhs (p := p) rhs
  ext β
  constructor
  · rintro ⟨w, hw, rfl⟩
    let v : Fin m → ℝ := fun i ↦ w (Fin.castAdd p i)
    let μ : Fin p → ℝ := fun j ↦ w (Fin.natAdd m j)
    have hwData := (mem_dual_feasible_region_iff stackedA h w).mp hw
    have hvec :=
      Matrix.submatrix_vecMul_equiv
        (Matrix.fromRows G (-(1 : Matrix (Fin p) (Fin p) ℝ)))
        w
        finSumFinEquiv.symm
        (Equiv.refl _)
    have hwSplit :
        (w ∘ finSumFinEquiv) ᵥ* Matrix.fromRows G (-(1 : Matrix (Fin p) (Fin p) ℝ)) = h := by
      -- Undo the row reindexing once so the stacked dual equation can be read blockwise.
      ext j
      calc
        ((w ∘ finSumFinEquiv) ᵥ* Matrix.fromRows G (-(1 : Matrix (Fin p) (Fin p) ℝ))) j =
            (w ᵥ* stackedA) j := by
              symm
              simpa [stackedA, Benders.subproblemMatrix] using congrFun hvec j
        _ = h j := congrFun hwData.1 j
    have hvμ : v ᵥ* G - μ = h := by
      -- Splitting the row equation isolates the slack block `μ = v G - h`.
      ext j
      have hvEq : ((w ∘ finSumFinEquiv) ∘ Sum.inl) = v := by
        funext i
        rfl
      have hμEq : ((w ∘ finSumFinEquiv) ∘ Sum.inr) = μ := by
        funext i
        rfl
      simpa [Matrix.vecMul_fromRows, hvEq, hμEq, Matrix.vecMul_neg, Matrix.vecMul_one,
        Pi.sub_apply, sub_eq_add_neg] using congrFun hwSplit j
    have hv_mem : v ∈ Benders.dualPolyhedron G h := by
      refine (Benders.mem_dualPolyhedron_iff G h v).2 ⟨?_, ?_⟩
      · intro i
        exact hwData.2 (Fin.castAdd p i)
      · intro j
        have hμ_nonneg : 0 ≤ μ j := hwData.2 (Fin.natAdd m j)
        have hμ_eq : (v ᵥ* G) j - h j = μ j := by
          have hj : (v ᵥ* G) j - μ j = h j := by
            simpa [Pi.sub_apply] using congrFun hvμ j
          linarith
        have : 0 ≤ (v ᵥ* G) j - h j := by
          rw [hμ_eq]
          exact hμ_nonneg
        exact sub_nonneg.mp this
    let wRaw : Fin m ⊕ Fin p → ℝ := w ∘ finSumFinEquiv
    have hwRaw_split : Sum.elim v μ = wRaw := by
      funext i
      cases i <;> rfl
    have hwComp : w ∘ finSumFinEquiv = wRaw := by
      funext i
      cases i <;> rfl
    have hobj : w ⬝ᵥ stackedb = v ⬝ᵥ rhs := by
      -- The lower block of the right-hand side is zero, so only the `v` block contributes.
      calc
        w ⬝ᵥ stackedb = (w ∘ finSumFinEquiv) ⬝ᵥ Sum.elim rhs (fun _ ↦ 0) := by
          simpa [wRaw, stackedb, Function.comp] using
            (comp_equiv_symm_dotProduct w (Sum.elim rhs (fun _ ↦ 0)) finSumFinEquiv.symm).symm
        _ = wRaw ⬝ᵥ Sum.elim rhs (fun _ ↦ 0) := by rw [hwComp]
        _ = (Sum.elim v μ) ⬝ᵥ Sum.elim rhs (fun _ ↦ 0) := by rw [hwRaw_split.symm]
        _ = v ⬝ᵥ rhs + μ ⬝ᵥ (fun _ ↦ 0) := by rw [sumElim_dotProduct_sumElim]
        _ = v ⬝ᵥ rhs := by simp
    exact ⟨v, hv_mem, hobj.symm⟩
  · rintro ⟨v, hv, rfl⟩
    let μ : Fin p → ℝ := v ᵥ* G - h
    let wRaw : Fin m ⊕ Fin p → ℝ := Sum.elim v μ
    let w : Fin (m + p) → ℝ := wRaw ∘ finSumFinEquiv.symm
    have hvData := (Benders.mem_dualPolyhedron_iff G h v).mp hv
    have hwSplit :
        wRaw ᵥ* Matrix.fromRows G (-(1 : Matrix (Fin p) (Fin p) ℝ)) = h := by
      -- The chosen slack block `μ = v G - h` makes the stacked dual equation hold exactly.
      ext j
      calc
        (wRaw ᵥ* Matrix.fromRows G (-(1 : Matrix (Fin p) (Fin p) ℝ))) j
            = (v ᵥ* G) j + (μ ᵥ* (-(1 : Matrix (Fin p) (Fin p) ℝ))) j := by
                simp [wRaw, Matrix.vecMul_fromRows]
        _ = (v ᵥ* G) j - μ j := by
              simp [Matrix.vecMul_neg, Matrix.vecMul_one, sub_eq_add_neg]
        _ = h j := by
              simp [μ, Pi.sub_apply]
    have hw_mem : w ∈ dual_feasible_region stackedA h := by
      rw [mem_dual_feasible_region_iff]
      refine ⟨?_, ?_⟩
      · -- Reindex the exact split equation back to the stacked row type.
        have hw_vec :=
          Matrix.submatrix_vecMul_equiv
            (Matrix.fromRows G (-(1 : Matrix (Fin p) (Fin p) ℝ)))
            w
            finSumFinEquiv.symm
            (Equiv.refl _)
        have hwComp : w ∘ finSumFinEquiv = wRaw := by
          funext i
          simp [w, wRaw]
        ext j
        have hEq :
            ((w ∘ finSumFinEquiv) ᵥ* Matrix.fromRows G (-(1 : Matrix (Fin p) (Fin p) ℝ))) j =
              (w ᵥ* stackedA) j := by
          symm
          simpa [stackedA, Benders.subproblemMatrix] using congrFun hw_vec j
        calc
          (w ᵥ* stackedA) j
              = ((w ∘ finSumFinEquiv) ᵥ* Matrix.fromRows G (-(1 : Matrix (Fin p) (Fin p) ℝ))) j := by
                  symm
                  exact hEq
          _ = (wRaw ᵥ* Matrix.fromRows G (-(1 : Matrix (Fin p) (Fin p) ℝ))) j := by rw [hwComp]
          _ = h j := congrFun hwSplit j
      · intro row
        rcases hsplit : finSumFinEquiv.symm row with i | j
        · have hr : row = finSumFinEquiv (Sum.inl i) := by
            simpa [hsplit] using (finSumFinEquiv.apply_symm_apply row).symm
          rw [hr]
          simpa [w, wRaw] using hvData.1 i
        · have hr : row = finSumFinEquiv (Sum.inr j) := by
            simpa [hsplit] using (finSumFinEquiv.apply_symm_apply row).symm
          rw [hr]
          have hj : 0 ≤ μ j := by
            have hdual : h j ≤ (v ᵥ* G) j := hvData.2 j
            simpa [μ, Pi.sub_apply] using sub_nonneg.mpr hdual
          simpa [w, wRaw] using hj
    have hobj : w ⬝ᵥ stackedb = v ⬝ᵥ rhs := by
      -- The constructed slack block again disappears against the zero lower block of `stackedb`.
      have hwComp : w ∘ finSumFinEquiv = wRaw := by
        funext i
        simp [w, wRaw]
      calc
        w ⬝ᵥ stackedb = (w ∘ finSumFinEquiv) ⬝ᵥ Sum.elim rhs (fun _ ↦ 0) := by
          simpa [w, wRaw, stackedb, Function.comp] using
            (comp_equiv_symm_dotProduct w (Sum.elim rhs (fun _ ↦ 0)) finSumFinEquiv.symm).symm
        _ = wRaw ⬝ᵥ Sum.elim rhs (fun _ ↦ 0) := by rw [hwComp]
        _ = (Sum.elim v μ) ⬝ᵥ Sum.elim rhs (fun _ ↦ 0) := rfl
        _ = v ⬝ᵥ rhs + μ ⬝ᵥ (fun _ ↦ 0) := by rw [sumElim_dotProduct_sumElim]
        _ = v ⬝ᵥ rhs := by simp
    exact ⟨w, hw_mem, hobj⟩

/-- For a feasible master point `x`, the fixed-`x` Benders subproblem
value equals the supremum allowed by the listed optimality cuts. When the dual polyhedron
is nonempty, the common value is the minimum listed extreme-point cut value. -/
lemma Benders.Affine.subproblemValue_eq_optimalityCutValue_of_extremePoints
    (A : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin m) (Fin p) ℝ)
    (b : Fin m → ℝ)
    (h : Fin p → ℝ)
    {qK : ℕ}
    (u : Fin qK → Fin m → ℝ)
    (hpoints : IsExtremePointRepresentativeFamily (Benders.dualPolyhedron G h) u) :
    ∀ x : Fin n → ℝ,
      x ∈ Benders.Affine.projectionSet A G b →
        Benders.subproblemValue G h (Benders.Affine.residual A b x) =
          Benders.Affine.optimalityCutValue A b u x := by
  classical
  intro x hx
  let rhs := Benders.Affine.residual A b x
  let stackedA := Benders.subproblemMatrix G
  let stackedb : Fin (m + p) → ℝ := Benders.subproblemRhs (p := p) rhs
  have hP : Set.Nonempty (primal_feasible_region stackedA stackedb) := by
    rcases (Benders.Affine.mem_projectionSet_iff A G b x).mp hx with ⟨y, hy⟩
    exact ⟨y, (Benders.mem_subproblemPrimalRegion_iff G rhs y).2 hy⟩
  have hPrimalImage :
      ((fun y : Fin p → ℝ ↦ ((h ⬝ᵥ y : ℝ) : EReal)) '' nonnegativePolyhedronLe G rhs) =
        ((fun y : Fin p → ℝ ↦ ((h ⬝ᵥ y : ℝ) : EReal)) '' primal_feasible_region stackedA stackedb) := by
    -- The fixed-`x` Benders objective owner uses exactly the same real objective on the same
    -- feasible set once the stacked primal adapter is applied.
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, (Benders.mem_subproblemPrimalRegion_iff G rhs y).2 hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, (Benders.mem_subproblemPrimalRegion_iff G rhs y).1 hy, rfl⟩
  have hDualImage :
      ((fun w : Fin (m + p) → ℝ ↦ ((w ⬝ᵥ stackedb : ℝ) : EReal)) '' dual_feasible_region stackedA h) =
        ((fun v : Fin m → ℝ ↦ ((v ⬝ᵥ rhs : ℝ) : EReal)) '' Benders.dualPolyhedron G h) := by
    -- Coercing the real dual-objective image to `EReal` preserves the exact image description.
    simpa [dual_objective_values, Set.image_image, stackedA, stackedb] using
      congrArg (Set.image (fun t : ℝ ↦ (t : EReal)))
        (Benders.stackedDualObjectiveValues_eq_dualPolyhedronImage G h rhs)
  have hdualEq :
      Benders.subproblemValue G h rhs =
        sInf ((fun v : Fin m → ℝ ↦ ((v ⬝ᵥ rhs : ℝ) : EReal)) '' Benders.dualPolyhedron G h) := by
    -- Extended-real linear programming duality identifies the primal `EReal` supremum with the dual `EReal` infimum as soon
    -- as the primal region is nonempty, and the adapters rewrite both owners back to the
    -- Benders-side objects.
    calc
      Benders.subproblemValue G h rhs
          = sSup ((fun y : Fin p → ℝ ↦ ((h ⬝ᵥ y : ℝ) : EReal)) '' primal_feasible_region stackedA stackedb) := by
              rw [Benders.subproblemValue, hPrimalImage]
      _ = sInf
            ((fun w : Fin (m + p) → ℝ ↦ ((w ⬝ᵥ stackedb : ℝ) : EReal)) '' dual_feasible_region stackedA h) := by
              exact LinearProgramming.linear_program_duality_eq_except_both_empty stackedA stackedb h (Or.inl hP)
      _ = sInf ((fun v : Fin m → ℝ ↦ ((v ⬝ᵥ rhs : ℝ) : EReal)) '' Benders.dualPolyhedron G h) := by
              rw [hDualImage]
  by_cases hQ : Set.Nonempty (Benders.dualPolyhedron G h)
  · have hQ_polyhedron : is_polyhedron (Benders.dualPolyhedron G h) :=
      Benders.dualPolyhedron_isPolyhedron G h
    have hQ_pointed : is_pointed ℝ (Benders.dualPolyhedron G h) :=
      Benders.dualPolyhedron_isPointed G h hQ
    have hExtremeNonempty :
        ((Benders.dualPolyhedron G h).extremePoints ℝ).Nonempty :=
      (polyhedron_extremePoints_nonempty_iff_is_pointed hQ_polyhedron hQ).2 hQ_pointed
    have hqK_nonzero : qK ≠ 0 := by
      -- A nonempty pointed polyhedron has an extreme point, so a representative family cannot be
      -- indexed by `Fin 0`.
      intro hqK_zero
      subst hqK_zero
      rcases hExtremeNonempty with ⟨vExt, hvExt⟩
      rcases hpoints.2.2 vExt hvExt with ⟨k, _⟩
      exact Fin.elim0 k
    have hExtremeRange :
        Set.range u = (Benders.dualPolyhedron G h).extremePoints ℝ := by
      ext v
      constructor
      · rintro ⟨k, rfl⟩
        exact hpoints.1 k
      · intro hv
        rcases hpoints.2.2 v hv with ⟨k, rfl⟩
        exact Set.mem_range_self k
    let k0 : Fin qK := ⟨0, Nat.pos_of_ne_zero hqK_nonzero⟩
    obtain ⟨kMin, hkMin_mem, hkMin⟩ :=
      Finset.exists_min_image (Finset.univ : Finset (Fin qK)) (fun k : Fin qK ↦ u k ⬝ᵥ rhs)
        (by exact ⟨k0, by simp [k0]⟩)
    have hkMin_le : ∀ k : Fin qK, u kMin ⬝ᵥ rhs ≤ u k ⬝ᵥ rhs := by
      intro k
      exact hkMin k (by simp)
    have hkMin_extreme : u kMin ∈ (Benders.dualPolyhedron G h).extremePoints ℝ := hpoints.1 kMin
    have hkMin_memQ : u kMin ∈ Benders.dualPolyhedron G h :=
      (mem_extremePoints_iff_left.mp hkMin_extreme).1
    have hkMin_isLeast :
        IsLeast ((fun v : Fin m → ℝ ↦ v ⬝ᵥ rhs) '' Benders.dualPolyhedron G h) (u kMin ⬝ᵥ rhs) := by
      refine ⟨?_, ?_⟩
      · -- The minimizing listed extreme point is itself a feasible dual point.
        exact Set.mem_image_of_mem (fun v : Fin m → ℝ ↦ v ⬝ᵥ rhs) hkMin_memQ
      · rintro _ ⟨v, hv, rfl⟩
        rcases exists_vertex_part_add_extreme_ray_part_of_mem_polyhedron
            hQ_polyhedron hQ_pointed hv with
          ⟨vertexPart, rayPart, hVertexHull, hRayHull, hv_split⟩
        have hRayNonneg : 0 ≤ rayPart ⬝ᵥ rhs := by
          -- Decompose the recession part into extreme rays and use `x ∈ Benders.Affine.projectionSet`
          -- to show every such ray has nonnegative value on the residual `rhs`.
          have hRayCone :
              rayPart ∈ Conic.cone ℝ {g : Fin m → ℝ |
                IsExtremeRayOfPolyhedron (Benders.dualPolyhedron G h) g} := by
            exact hRayHull
          rcases Conic.mem_cone_iff.mp hRayCone with ⟨q, s, hs_source, hs_comb⟩
          rcases Conic.isConicCombination_iff.mp hs_comb with ⟨coeff, hcoeff_nonneg, hrepr⟩
          have hcutAll :
              ∀ g : Fin m → ℝ, g ∈ Benders.dualCone G → 0 ≤ g ⬝ᵥ rhs := by
            have hxCuts :
                x ∈ {x : Fin n → ℝ |
                  ∀ v : Fin m → ℝ, v ∈ Benders.dualCone G → 0 ≤ v ⬝ᵥ Benders.Affine.residual A b x} := by
              simpa [Benders.Affine.projectionSet_eq_allDualConeCuts A G b] using hx
            simpa [rhs] using hxCuts
          calc
            0 ≤ ∑ j : Fin q, coeff j * (s j ⬝ᵥ rhs) := by
                  refine Finset.sum_nonneg ?_
                  intro j hj
                  exact mul_nonneg (hcoeff_nonneg j)
                    (hcutAll (s j)
                      (Benders.mem_dualCone_of_isExtremeRay_dualPolyhedron G h hQ
                        (hs_source j)))
            _ = (∑ j : Fin q, coeff j • s j) ⬝ᵥ rhs := by
                  calc
                    ∑ j : Fin q, coeff j * (s j ⬝ᵥ rhs)
                        = ∑ j : Fin q, (coeff j • s j) ⬝ᵥ rhs := by
                            simp [smul_eq_mul]
                    _ = (∑ j : Fin q, coeff j • s j) ⬝ᵥ rhs := by
                          symm
                          simpa using
                            (sum_dotProduct Finset.univ (fun j : Fin q ↦ coeff j • s j) rhs)
            _ = rayPart ⬝ᵥ rhs := by rw [hrepr]
        have hVertexListed : vertexPart ∈ convexHull ℝ (Set.range u) := by
          -- Replace the ambient extreme-point set by the listed representative family.
          rw [hExtremeRange]
          exact hVertexHull
        rcases mem_convexHull_range_iff_exists_barycentric_weights_fintype.mp hVertexListed with
          ⟨lam, hlam_nonneg, hlam_sum, hVertexRepr⟩
        have hkMin_le_vertex :
            u kMin ⬝ᵥ rhs ≤ vertexPart ⬝ᵥ rhs := by
          -- The minimum listed value is bounded above by any barycentric average of listed values.
          calc
            u kMin ⬝ᵥ rhs
                = (∑ k : Fin qK, lam k) * (u kMin ⬝ᵥ rhs) := by rw [hlam_sum, one_mul]
            _ = ∑ k : Fin qK, lam k * (u kMin ⬝ᵥ rhs) := by
                  simpa using
                    (Finset.sum_mul Finset.univ (fun k : Fin qK ↦ lam k) (u kMin ⬝ᵥ rhs))
            _ ≤ ∑ k : Fin qK, lam k * (u k ⬝ᵥ rhs) := by
                  refine Finset.sum_le_sum ?_
                  intro k hk
                  exact mul_le_mul_of_nonneg_left (hkMin_le k) (hlam_nonneg k)
            _ = (∑ k : Fin qK, lam k • u k) ⬝ᵥ rhs := by
                  calc
                    ∑ k : Fin qK, lam k * (u k ⬝ᵥ rhs)
                        = ∑ k : Fin qK, (lam k • u k) ⬝ᵥ rhs := by
                            simp [smul_eq_mul]
                    _ = (∑ k : Fin qK, lam k • u k) ⬝ᵥ rhs := by
                          symm
                          simpa using
                            (sum_dotProduct Finset.univ (fun k : Fin qK ↦ lam k • u k) rhs)
            _ = vertexPart ⬝ᵥ rhs := by rw [hVertexRepr]
        calc
          u kMin ⬝ᵥ rhs ≤ vertexPart ⬝ᵥ rhs := hkMin_le_vertex
          _ ≤ vertexPart ⬝ᵥ rhs + rayPart ⬝ᵥ rhs := by linarith
          _ = v ⬝ᵥ rhs := by
                calc
                  vertexPart ⬝ᵥ rhs + rayPart ⬝ᵥ rhs = (vertexPart + rayPart) ⬝ᵥ rhs := by
                    symm
                    exact add_dotProduct vertexPart rayPart rhs
                  _ = v ⬝ᵥ rhs := by rw [hv_split]
    have hkMin_isGreatest :
        IsGreatest (Benders.Affine.optimalityCutSet A b u x) (u kMin ⬝ᵥ rhs) := by
      refine ⟨?_, ?_⟩
      · -- The minimum listed value satisfies every optimality cut.
        rw [Benders.Affine.mem_optimalityCutSet_iff]
        intro k
        exact hkMin_le k
      · intro η hη
        -- Any feasible cut value is below each listed point, hence below the minimum one.
        exact (Benders.Affine.mem_optimalityCutSet_iff A b u x η).mp hη kMin
    have hOptEq :
        Benders.Affine.optimalityCutValue A b u x = ((u kMin ⬝ᵥ rhs : ℝ) : EReal) := by
      -- The optimality-cut owner is the `EReal` image of a real set with greatest element
      -- `u kMin ⋅ rhs`.
      exact (EReal.isGreatest_image_coe hkMin_isGreatest).csSup_eq
    have hDualEqMin :
        sInf ((fun v : Fin m → ℝ ↦ ((v ⬝ᵥ rhs : ℝ) : EReal)) '' Benders.dualPolyhedron G h) =
          ((u kMin ⬝ᵥ rhs : ℝ) : EReal) := by
      -- The minimum listed extreme point is also the least value on the whole dual polyhedron.
      simpa [Set.image_image] using (EReal.isLeast_image_coe hkMin_isLeast).csInf_eq
    calc
      Benders.subproblemValue G h rhs =
          sInf ((fun v : Fin m → ℝ ↦ ((v ⬝ᵥ rhs : ℝ) : EReal)) '' Benders.dualPolyhedron G h) :=
            hdualEq
      _ = ((u kMin ⬝ᵥ rhs : ℝ) : EReal) := hDualEqMin
      _ = Benders.Affine.optimalityCutValue A b u x := hOptEq.symm
  · have hQempty : Benders.dualPolyhedron G h = (∅ : Set (Fin m → ℝ)) := by
      rwa [Set.not_nonempty_iff_eq_empty] at hQ
    have hSubTop : Benders.subproblemValue G h rhs = ⊤ := by
      -- When the dual polyhedron is empty, the dual `EReal` infimum is `⊤`, so the primal value
      -- is unbounded above by linear programming duality.
      rw [hdualEq, hQempty]
      simp
    have hqK_zero : qK = 0 := by
      -- Otherwise some listed point would belong to the empty dual polyhedron.
      by_contra hqK_nonzero
      let k : Fin qK := ⟨0, Nat.pos_of_ne_zero hqK_nonzero⟩
      have hk_mem :
          u k ∈ Benders.dualPolyhedron G h :=
        (mem_extremePoints_iff_left.mp (hpoints.1 k)).1
      simpa [hQempty] using hk_mem
    have hOptTop : Benders.Affine.optimalityCutValue A b u x = ⊤ := by
      subst hqK_zero
      have hCuts :
          Benders.Affine.optimalityCutSet A b u x = (Set.univ : Set ℝ) := by
        ext η
        rw [Benders.Affine.mem_optimalityCutSet_iff]
        simp
      rw [Benders.Affine.optimalityCutValue, Benders.optimalityCutValue]
      change sSup ((fun η : ℝ ↦ (η : EReal)) '' Benders.Affine.optimalityCutSet A b u x) = ⊤
      rw [hCuts]
      exact EReal.sSup_image_coe_eq_top_of_not_bddAbove (s := (Set.univ : Set ℝ)) (by
        intro hBdd
        rcases hBdd with ⟨M, hM⟩
        have hUpper := hM (by simp : M + 1 ∈ (Set.univ : Set ℝ))
        linarith)
    exact hSubTop.trans hOptTop.symm

/-- If the family `u` is a representative family of the extreme points
of the dual polyhedron `Q = {v ∈ ℝ^m_+ | v G ≥ h}` and the family `r` is a representative
family of the extreme rays of the cone `C = {v ∈ ℝ^m_+ | v G ≥ 0}`, then the mixed
problem has the same value as the Benders master reformulation with
optimality cuts
`η ≤ u^k (b - A x)` and feasibility cuts `r^j (b - A x) ≥ 0`. -/
theorem Benders.Affine.originalValue_eq_masterValue
    (A : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin m) (Fin p) ℝ)
    (b : Fin m → ℝ)
    (X : Set (Fin n → ℝ))
    (c : Fin n → ℝ)
    (h : Fin p → ℝ)
    {qK qJ : ℕ}
    (u : Fin qK → Fin m → ℝ)
    (r : Fin qJ → Fin m → ℝ)
    (hpoints :
      IsExtremePointRepresentativeFamily (Benders.dualPolyhedron G h) u)
    (hrays : IsExtremeRayRepresentativeFamily (Benders.dualCone G) r) :
    Benders.Affine.originalValue A G b X c h = Benders.Affine.masterValue A b X u r c := by
  have hproj :
      Benders.Affine.projectionSet A G b = Benders.Affine.feasibilityCutSet A b r := by
    -- The listed extreme rays generate the full dual cone, so the raywise cuts already imply all
    -- dual-cone inequalities.
    exact Benders.Affine.projectionSet_eq_feasibilityCutSet_of_extremeRays A G b r hrays
  have hsubproblem :
      ∀ x : Fin n → ℝ,
        x ∈ Benders.Affine.projectionSet A G b →
          Benders.subproblemValue G h (Benders.Affine.residual A b x) =
            Benders.Affine.optimalityCutValue A b u x := by
    exact Benders.Affine.subproblemValue_eq_optimalityCutValue_of_extremePoints A G b h u hpoints
  -- Once the affine projection and subproblem identities are available, the generic
  -- Benders bridge finishes the value equality immediately.
  exact Benders.originalValue_eq_masterValue
    (Benders.Affine.residual A b)
    G
    X
    (fun x ↦ c ⬝ᵥ x)
    h
    u
    r
    hproj
    hsubproblem
