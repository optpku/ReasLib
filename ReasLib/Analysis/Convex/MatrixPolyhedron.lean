module

import Mathlib.Algebra.CharP.Invertible
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Geometry.Convex.Cone.DualFinite
public import Mathlib.Geometry.Convex.Cone.Face.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Constructions
public import ReasLib.Analysis.Convex.MinimalFace
public import ReasLib.Analysis.Convex.RecessionCone.Set
public import ReasLib.Optimization.LinearProgramming

public section

open scoped Matrix
open PointedCone

variable {n : ℕ}

/-- A subset `P` of `ℝ^n` is a polyhedron if there are finitely many
linear inequalities `A *ᵥ x ≤ b` whose solution set is exactly `P`. -/
@[expose] def is_polyhedron (P : Set (Fin n → ℝ)) : Prop :=
  ∃ m : ℕ, ∃ A : Matrix (Fin m) (Fin n) ℝ, ∃ b : Fin m → ℝ,
    P = primal_feasible_region A b

/-- A set is a polyhedron exactly when it admits a finite linear-inequality presentation. -/
theorem is_polyhedron_iff {P : Set (Fin n → ℝ)} :
    is_polyhedron P ↔
      ∃ m : ℕ, ∃ A : Matrix (Fin m) (Fin n) ℝ, ∃ b : Fin m → ℝ,
        P = primal_feasible_region A b := by
  rfl

/-- Reindexing the coordinates of a finite matrix feasible region permutes the columns of
the constraint matrix and leaves the right-hand side fixed. -/
theorem primal_feasible_region.image_funCongrLeft
    {n k m : ℕ}
    (e : Fin n ≃ Fin k)
    (A : Matrix (Fin m) (Fin k) ℝ)
    (b : Fin m → ℝ) :
    (LinearEquiv.funCongrLeft ℝ ℝ e '' primal_feasible_region A b) =
      primal_feasible_region (fun i j ↦ A i (e j)) b := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    -- Reindex the coordinates in the defining inequalities once and keep the same rows.
    intro i
    have hrow :
        (((fun i j ↦ A i (e j)) *ᵥ (LinearEquiv.funCongrLeft ℝ ℝ e x)) i) =
          (A *ᵥ x) i := by
      have hsum :
          ∑ j : Fin n, A i (e j) * x (e j) = ∑ j : Fin k, A i j * x j := by
        simpa using Equiv.sum_comp e (fun j : Fin k ↦ A i j * x j)
      simpa [Matrix.mulVec, dotProduct, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
        using hsum
    exact hrow.symm ▸ hx i
  · intro hy
    refine ⟨(LinearEquiv.funCongrLeft ℝ ℝ e).symm y, ?_, ?_⟩
    · -- The inverse reindexing satisfies exactly the original row inequalities.
      intro i
      have hrow :
          ((A *ᵥ ((LinearEquiv.funCongrLeft ℝ ℝ e).symm y)) i) =
            (((fun i j ↦ A i (e j)) *ᵥ y) i) := by
        have hsum :
            ∑ j : Fin k, A i j * y (e.symm j) = ∑ j : Fin n, A i (e j) * y j := by
          simpa using (Equiv.sum_comp e (fun j : Fin k ↦ A i j * y (e.symm j))).symm
        simpa [Matrix.mulVec, dotProduct, LinearEquiv.funCongrLeft_symm,
          LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply] using hsum
      exact hrow ▸ hy i
    · ext j
      simp [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]

/-- Stacking two matrix systems with `Fin.append` presents the
intersection of the corresponding polyhedra. -/
private theorem polyhedronLeSet_inter_eq_append
    {m p : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ)
    (d : Fin p → ℝ) :
    primal_feasible_region A b ∩ primal_feasible_region C d =
      primal_feasible_region (Fin.append A C) (Fin.append b d) := by
  ext x
  constructor
  · rintro ⟨hxA, hxC⟩
    rw [mem_primal_feasible_region_iff A b x] at hxA
    rw [mem_primal_feasible_region_iff C d x] at hxC
    rw [mem_primal_feasible_region_iff]
    -- Each block of the appended system is discharged by the matching input polyhedron.
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro i
      simpa [Matrix.mulVec] using hxA i
    · intro i
      simpa [Matrix.mulVec] using hxC i
  · intro hx
    rw [mem_primal_feasible_region_iff] at hx
    refine ⟨?_, ?_⟩
    · -- Restrict the stacked system to the first block of rows.
      rw [mem_primal_feasible_region_iff]
      intro i
      simpa [Matrix.mulVec] using hx (Fin.castAdd p i)
    · -- Restrict the stacked system to the second block of rows.
      rw [mem_primal_feasible_region_iff]
      intro i
      simpa [Matrix.mulVec] using hx (Fin.natAdd m i)

/-- The intersection of two polyhedra is a polyhedron. -/
theorem is_polyhedron.inter
    {P Q : Set (Fin n → ℝ)}
    (hP : is_polyhedron P)
    (hQ : is_polyhedron Q) :
    is_polyhedron (P ∩ Q) := by
  rcases is_polyhedron_iff.mp hP with ⟨m, A, b, rfl⟩
  rcases is_polyhedron_iff.mp hQ with ⟨p, C, d, rfl⟩
  -- Present both polyhedra by matrices and then stack the rows.
  refine (is_polyhedron_iff).2 ⟨m + p, Fin.append A C, Fin.append b d, ?_⟩
  exact polyhedronLeSet_inter_eq_append A b C d

/-- The empty set in `ℝ^n` is a polyhedron, cut out by the infeasible inequality `0 ≤ -1`. -/
lemma is_polyhedron.empty : is_polyhedron (∅ : Set (Fin n → ℝ)) := by
  refine is_polyhedron_iff.mpr ⟨1, 0, fun _ ↦ -1, ?_⟩
  ext x
  rw [mem_primal_feasible_region_iff]
  constructor
  · exact False.elim
  · intro hx
    have h := hx (0 : Fin 1)
    simp at h
    exact (by linarith : False).elim

/-- Every polyhedron defined by a finite system of real linear inequalities is convex. -/
lemma is_polyhedron.convex
    {n : ℕ} {P : Set (Fin n → ℝ)} (hP : is_polyhedron P) :
    Convex ℝ P := by
  rcases is_polyhedron_iff.mp hP with ⟨m, A, b, rfl⟩
  exact convex_primal_feasible_region A b

/-- Every polyhedron defined by a finite system of real linear inequalities is closed. -/
lemma is_polyhedron.isClosed {P : Set (Fin n → ℝ)} (hP : is_polyhedron P) :
    IsClosed P := by
  rcases is_polyhedron_iff.mp hP with ⟨m, A, b, rfl⟩
  -- The defining region is the intersection of its closed row halfspaces.
  rw [show primal_feasible_region A b =
      ⋂ i : Fin m, {x : Fin n → ℝ | (A *ᵥ x) i ≤ b i} by
    ext x
    rw [mem_primal_feasible_region_iff]
    simp only [Set.mem_iInter, Set.mem_setOf_eq, Pi.le_def]]
  refine isClosed_iInter fun i ↦ isClosed_le ?_ continuous_const
  exact (continuous_apply i).comp A.mulVecLin.continuous_of_finiteDimensional

/-- The solution set of a finite real matrix inequality `A *ᵥ x ≤ b` is closed. -/
lemma isClosed_primal_feasible_region {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) ℝ) (b : Fin m → ℝ) :
    IsClosed (primal_feasible_region A b) :=
  (is_polyhedron_iff.mpr ⟨m, A, b, rfl⟩).isClosed

/-- Translating a finite real polyhedron by any vector preserves polyhedrality. -/
lemma is_polyhedron.translate (xbar : Fin n → ℝ) {P : Set (Fin n → ℝ)}
    (hP : is_polyhedron P) :
    is_polyhedron ((fun z : Fin n → ℝ ↦ xbar + z) '' P) := by
  rcases is_polyhedron_iff.mp hP with ⟨m, A, b, rfl⟩
  refine is_polyhedron_iff.mpr ⟨m, A, fun i ↦ b i + (A *ᵥ xbar) i, ?_⟩
  ext x
  rw [mem_primal_feasible_region_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hzle := (mem_primal_feasible_region_iff A b z).mp hz
    rw [Matrix.mulVec_add]
    intro i
    simpa only [Pi.add_apply, add_comm ((A *ᵥ xbar) i)] using
      add_le_add_right (hzle i) ((A *ᵥ xbar) i)
  · intro hx
    have hsum : xbar + (x - xbar) = x := by rw [add_comm, sub_add_cancel]
    refine ⟨x - xbar, (mem_primal_feasible_region_iff A b _).mpr ?_, hsum⟩
    rw [← hsum, Matrix.mulVec_add] at hx
    intro i
    have hi := hx i
    change (A *ᵥ xbar) i + (A *ᵥ (x - xbar)) i ≤ b i + (A *ᵥ xbar) i at hi
    linarith

/-- A set of real coordinate vectors is a rational polyhedron if it is cut out by
finitely many linear inequalities with rational coefficients and a rational right-hand side. -/
@[expose] def is_rational_polyhedron (P : Set (Fin n → ℝ)) : Prop :=
  ∃ m : ℕ, ∃ A : Matrix (Fin m) (Fin n) ℚ, ∃ b : Fin m → ℚ,
    P = rational_matrix_polyhedron A b

/-- A set is a rational polyhedron exactly when it admits a rational matrix presentation. -/
theorem is_rational_polyhedron_iff {P : Set (Fin n → ℝ)} :
    is_rational_polyhedron P ↔
      ∃ m : ℕ, ∃ A : Matrix (Fin m) (Fin n) ℚ, ∃ b : Fin m → ℚ,
        P = rational_matrix_polyhedron A b := by
  rfl

/-- A homogeneous finite matrix-inequality system is the dual cone of the finite set of negated
row vectors of its defining matrix. -/
theorem primal_feasible_region_zero_eq_dual_neg_rows
    {m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    primal_feasible_region A (0 : Fin m → ℝ) =
      (dual (dotProductBilin ℝ ℝ) (Set.range fun i : Fin m ↦ -(A i)) :
        Set (Fin n → ℝ)) := by
  ext x
  constructor
  · intro hx
    change ∀ ⦃y : Fin n → ℝ⦄, y ∈ Set.range (fun i : Fin m ↦ -(A i)) →
      0 ≤ dotProductBilin ℝ ℝ y x
    intro y hy
    rcases hy with ⟨i, rfl⟩
    simpa [dotProductBilin, Matrix.mulVec, dotProduct] using neg_nonneg.mpr (hx i)
  · intro hx
    change A *ᵥ x ≤ 0
    intro i
    exact neg_nonneg.mp <| by
      have hxi : 0 ≤ dotProductBilin ℝ ℝ (-(A i)) x :=
        hx (show -(A i) ∈ Set.range (fun i : Fin m ↦ -(A i)) by exact ⟨i, rfl⟩)
      simpa [dotProductBilin, Matrix.mulVec, dotProduct] using hxi

/-- A subset `C` of `ℝ^n` is a polyhedral cone if it is the
intersection of finitely many half-spaces whose boundary hyperplanes all contain the origin,
equivalently if it is the underlying set of a dually finitely generated pointed cone for the
standard dot-product pairing on `ℝ^n`. -/
@[expose] def is_polyhedral_cone (C : Set (Fin n → ℝ)) : Prop :=
  ∃ K : PointedCone ℝ (Fin n → ℝ),
    K.DualFG (dotProductBilin ℝ ℝ) ∧ (K : Set (Fin n → ℝ)) = C

/-- A set is a polyhedral cone exactly when it is the underlying set of a dually finitely
generated pointed cone for the standard dot-product pairing. -/
theorem is_polyhedral_cone_iff_exists_dualFG {C : Set (Fin n → ℝ)} :
    is_polyhedral_cone C ↔
      ∃ K : PointedCone ℝ (Fin n → ℝ),
        K.DualFG (dotProductBilin ℝ ℝ) ∧ (K : Set (Fin n → ℝ)) = C := by
  rfl

/-- A set is a polyhedral cone exactly when it admits a homogeneous matrix-inequality
presentation. -/
theorem is_polyhedral_cone_iff {C : Set (Fin n → ℝ)} :
    is_polyhedral_cone C ↔
      ∃ m : ℕ, ∃ A : Matrix (Fin m) (Fin n) ℝ,
        C = primal_feasible_region A (0 : Fin m → ℝ) := by
  constructor
  · rintro ⟨K, hK, rfl⟩
    rcases hK with ⟨s, hs⟩
    let e : Fin s.card ≃ ↥s := (Finset.equivFin s).symm
    let A : Matrix (Fin s.card) (Fin n) ℝ := fun i j ↦ -((e i).1 j)
    have hKset :
        (K : Set (Fin n → ℝ)) =
          (dual (dotProductBilin ℝ ℝ) (s : Set (Fin n → ℝ)) : Set (Fin n → ℝ)) := by
      simpa using congrArg (fun L : PointedCone ℝ (Fin n → ℝ) ↦ (L : Set (Fin n → ℝ))) hs.symm
    have hs_range : Set.range (fun i : Fin s.card ↦ -(A i)) = (s : Set (Fin n → ℝ)) := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        change -(A i) ∈ (s : Set (Fin n → ℝ))
        have hrow : -(A i) = (e i).1 := by
          ext j
          simp [A]
        rw [hrow]
        exact (e i).2
      · intro hx
        refine ⟨e.symm ⟨x, hx⟩, ?_⟩
        ext j
        simp [A]
    refine ⟨s.card, A, ?_⟩
    calc
      (K : Set (Fin n → ℝ))
          = (dual (dotProductBilin ℝ ℝ) (s : Set (Fin n → ℝ)) : Set (Fin n → ℝ)) := hKset
      _ = (dual (dotProductBilin ℝ ℝ) (Set.range fun i : Fin s.card ↦ -(A i)) :
            Set (Fin n → ℝ)) := by rw [hs_range]
      _ = primal_feasible_region A (0 : Fin s.card → ℝ) := by
        symm
        exact primal_feasible_region_zero_eq_dual_neg_rows A
  · rintro ⟨m, A, rfl⟩
    refine ⟨dual (dotProductBilin ℝ ℝ) (Set.range fun i : Fin m ↦ -(A i)),
      PointedCone.DualFG.dual_of_finite (dotProductBilin ℝ ℝ)
        (Set.finite_range fun i : Fin m ↦ -(A i)), ?_⟩
    symm
    exact primal_feasible_region_zero_eq_dual_neg_rows A

/-- The origin belongs to every homogeneous matrix cone. -/
lemma zero_mem_matrix_cone
    {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {C : Set (Fin n → ℝ)}
    (hA : C = primal_feasible_region A (0 : Fin m → ℝ)) :
    (0 : Fin n → ℝ) ∈ C := by
  -- Rewriting the cone as the homogeneous solution set reduces the claim to `A *ᵥ 0 = 0`.
  rw [hA]
  change A *ᵥ (0 : Fin n → ℝ) ≤ 0
  simp

/-- Homogeneous matrix cones are closed under nonnegative
scaling. -/
lemma smul_mem_matrix_cone
    {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {C : Set (Fin n → ℝ)}
    (hA : C = primal_feasible_region A (0 : Fin m → ℝ))
    {x : Fin n → ℝ} (hx : x ∈ C) {a : ℝ} (ha : 0 ≤ a) :
    a • x ∈ C := by
  -- Each defining inequality scales by the same nonnegative factor.
  rw [hA] at hx ⊢
  change A *ᵥ (a • x) ≤ 0
  have hscaled : a • (A *ᵥ x) ≤ a • (0 : Fin _ → ℝ) :=
    smul_le_smul_of_nonneg_left hx ha
  simpa [Matrix.mulVec_smul] using hscaled

/-- The origin belongs to the feasible region of a homogeneous matrix system. -/
lemma matrix_polyhedral_cone_zero_mem {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (0 : Fin n → ℝ) ∈ primal_feasible_region A 0 :=
  zero_mem_matrix_cone (A := A) rfl

/-- The feasible region of a homogeneous matrix system is closed under addition. -/
lemma Matrix.add_mem_homogeneous_region {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {x y : Fin n → ℝ}
    (hx : x ∈ primal_feasible_region A 0) (hy : y ∈ primal_feasible_region A 0) :
    x + y ∈ primal_feasible_region A 0 := by
  intro i
  simpa [Matrix.mulVec_add] using add_le_add (hx i) (hy i)

/-- The feasible region of a homogeneous matrix system is closed under nonnegative scaling. -/
lemma matrix_polyhedral_cone_nonneg_smul_mem {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {x : Fin n → ℝ} (hx : x ∈ primal_feasible_region A 0) {a : ℝ} (ha : 0 ≤ a) :
    a • x ∈ primal_feasible_region A 0 :=
  smul_mem_matrix_cone (A := A) rfl hx ha

/-- The cone with carrier given by the homogeneous matrix inequalities `A *ᵥ x ≤ 0`. -/
@[expose] def matrix_polyhedral_cone_pointedCone {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) : PointedCone ℝ (Fin n → ℝ) where
  carrier := primal_feasible_region A 0
  zero_mem' := matrix_polyhedral_cone_zero_mem A
  add_mem' := Matrix.add_mem_homogeneous_region A
  smul_mem' := fun a _ hx ↦ matrix_polyhedral_cone_nonneg_smul_mem A hx a.2

/-- The lineality space of a nonempty polyhedron is the kernel of its
defining matrix. -/
lemma linealitySpace_primal_feasible_region_eq_kernel
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (h_nonempty : (primal_feasible_region A b).Nonempty) :
    linealitySpace ℝ (primal_feasible_region A b) = {r : Fin n → ℝ | A *ᵥ r = 0} := by
  ext r
  constructor
  · intro hr
    rw [mem_linealitySpace_iff] at hr
    obtain ⟨x₀, hx₀⟩ := h_nonempty
    ext i
    by_contra hri
    let a : ℝ := (b i - (A *ᵥ x₀) i + 1) / (A *ᵥ r) i
    have ha_mem : x₀ + a • r ∈ primal_feasible_region A b := hr hx₀ a
    have ha_le : (A *ᵥ (x₀ + a • r)) i ≤ b i := ha_mem i
    have hmul :
        a * (A *ᵥ r) i =
          b i - (A *ᵥ x₀) i + 1 := by
      dsimp [a]
      exact div_mul_cancel₀ _ hri
    have ha_eq : (A *ᵥ (x₀ + a • r)) i = b i + 1 := by
      calc
        (A *ᵥ (x₀ + a • r)) i = (A *ᵥ x₀) i + a * (A *ᵥ r) i := by
          simp [a, Matrix.mulVec_add, Matrix.mulVec_smul]
        _ = (A *ᵥ x₀) i + (b i - (A *ᵥ x₀) i + 1) := by
          rw [hmul]
        _ = b i + 1 := by ring
    linarith
  · intro hr
    rw [mem_linealitySpace_iff]
    intro x hx a
    change A *ᵥ (x + a • r) ≤ b
    intro i
    have hri : (A *ᵥ r) i = 0 := by
      simpa using congrArg (fun v ↦ v i) hr
    simpa [Matrix.mulVec_add, Matrix.mulVec_smul, hri] using hx i

/-- In a homogeneous matrix cone, the lineality space is the
kernel of the defining matrix. -/
lemma mem_linealitySpace_iff_mulVec_eq_zero
    {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {C : Set (Fin n → ℝ)} {r : Fin n → ℝ}
    (hA : C = primal_feasible_region A (0 : Fin m → ℝ)) :
    r ∈ linealitySpace ℝ C ↔ A *ᵥ r = 0 := by
  rw [mem_linealitySpace_iff]
  constructor
  · intro hr
    have h0C : (0 : Fin n → ℝ) ∈ C := zero_mem_matrix_cone hA
    have hrC : r ∈ C := by
      simpa using hr h0C 1
    have hnegC : -r ∈ C := by
      simpa using hr h0C (-1)
    rw [hA] at hrC hnegC
    ext i
    have hle : (A *ᵥ r) i ≤ 0 := hrC i
    have hnegle : -((A *ᵥ r) i) ≤ 0 := by
      simpa [Matrix.mulVec_neg] using hnegC i
    exact le_antisymm hle (neg_nonpos.mp hnegle)
  · intro hr x hx a
    -- The equality `A *ᵥ r = 0` shows that every translate by `a • r` stays feasible.
    rw [hA] at hx ⊢
    change A *ᵥ (x + a • r) ≤ 0
    have htranslate : A *ᵥ (x + a • r) = A *ᵥ x := by
      calc
        A *ᵥ (x + a • r) = A *ᵥ x + A *ᵥ (a • r) := by
          rw [Matrix.mulVec_add]
        _ = A *ᵥ x + a • (A *ᵥ r) := by
          rw [Matrix.mulVec_smul]
        _ = A *ᵥ x := by
          rw [hr, smul_zero, add_zero]
    change A *ᵥ (x + a • r) ≤ 0
    rw [htranslate]
    exact hx

/-- The lineality space of a homogeneous matrix cone is
nonempty. -/
lemma linealitySpace_nonempty_of_matrix_cone
    {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {C : Set (Fin n → ℝ)}
    (hA : C = primal_feasible_region A (0 : Fin m → ℝ)) :
    (linealitySpace ℝ C).Nonempty := by
  rw [hA]
  exact ⟨0, zero_mem_linealitySpace⟩

/-- The lineality space is an extreme face of a homogeneous
matrix cone. -/
lemma linealitySpace_isExtreme_of_matrix_cone
    {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {C : Set (Fin n → ℝ)}
    (hA : C = primal_feasible_region A (0 : Fin m → ℝ)) :
    IsExtreme ℝ C (linealitySpace ℝ C) := by
  rw [hA, primal_feasible_region_zero_eq_dual_neg_rows]
  let K := dual (dotProductBilin ℝ ℝ) (Set.range fun i : Fin m ↦ -(A i))
  change IsExtreme ℝ (K : Set (Fin n → ℝ)) (linealitySpace ℝ (K : Set (Fin n → ℝ)))
  rw [← K.coe_lineal_eq_linealitySpace]
  exact (PointedCone.IsFaceOf.lineal K).isExtreme

/-- Every nonempty extreme face of a homogeneous matrix cone
contains the origin. -/
lemma zero_mem_of_nonempty_extreme_face_of_matrix_cone
    {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {C G : Set (Fin n → ℝ)}
    (hA : C = primal_feasible_region A (0 : Fin m → ℝ))
    (hGne : G.Nonempty) (hG : IsExtreme ℝ C G) :
    (0 : Fin n → ℝ) ∈ G := by
  rcases hGne with ⟨g, hgG⟩
  -- Put `g` on the open segment from `0` to `2 • g` and use extremality to recover `0 ∈ G`.
  have h0C : (0 : Fin n → ℝ) ∈ C := zero_mem_matrix_cone hA
  have hgC : g ∈ C := hG.subset hgG
  have h2gC : (2 : ℝ) • g ∈ C := smul_mem_matrix_cone hA hgC zero_le_two
  have hsegment : g ∈ openSegment ℝ (0 : Fin n → ℝ) ((2 : ℝ) • g) := by
    simpa [two_smul] using (mem_openSegment_sub_add g g)
  exact hG.left_mem_of_mem_openSegment h0C h2gC hgG hsegment

/-- Every nonempty extreme face of a homogeneous matrix cone
contains the lineality space. -/
lemma linealitySpace_subset_of_nonempty_extreme_face
    {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {C G : Set (Fin n → ℝ)}
    (hA : C = primal_feasible_region A (0 : Fin m → ℝ))
    (hGne : G.Nonempty) (hG : IsExtreme ℝ C G) :
    linealitySpace ℝ C ⊆ G := by
  intro r hr
  -- Once `0 ∈ G`, the midpoint identity `0 ∈ openSegment (-r) r` forces `r ∈ G`.
  have hzeroG : (0 : Fin n → ℝ) ∈ G :=
    zero_mem_of_nonempty_extreme_face_of_matrix_cone hA hGne hG
  rw [mem_linealitySpace_iff_mulVec_eq_zero hA] at hr
  have hrC : r ∈ C := by
    rw [hA]
    change A *ᵥ r ≤ 0
    simp [hr]
  have hneg : A *ᵥ (-r) = 0 := by
    simp [Matrix.mulVec_neg, hr]
  have hnegC : -r ∈ C := by
    rw [hA]
    change A *ᵥ (-r) ≤ 0
    simp [hneg]
  have hsegment : (0 : Fin n → ℝ) ∈ openSegment ℝ (-r) r := by
    simpa using (mem_openSegment_sub_add (0 : Fin n → ℝ) r)
  exact hG.right_mem_of_mem_openSegment hnegC hrC hzeroG hsegment

/-- For any polyhedral cone `C ⊆ ℝ^n`, its lineality space is a minimal
face of `C`. -/
theorem linealitySpace_isMinimalFaceOf_polyhedralCone
    {n : ℕ} {C : Set (Fin n → ℝ)} (hC : is_polyhedral_cone C) :
    IsMinimalFaceOf ℝ C (linealitySpace ℝ C) := by
  rcases (is_polyhedral_cone_iff.mp hC) with ⟨m, A, hA⟩
  -- The matrix presentation supplies nonemptiness, extremality, and the minimality inclusion.
  rw [isMinimalFaceOf_iff]
  refine ⟨linealitySpace_nonempty_of_matrix_cone hA, linealitySpace_isExtreme_of_matrix_cone hA, ?_⟩
  intro G hGne hG _hsubset
  exact linealitySpace_subset_of_nonempty_extreme_face hA hGne hG

/-- If `F` is a minimal face of a polyhedral cone `C ⊆ ℝ^n`, then
`F` is exactly the lineality space of `C`. -/
theorem minimalFace_eq_linealitySpace_of_polyhedralCone
    {n : ℕ} {C F : Set (Fin n → ℝ)} (hC : is_polyhedral_cone C) (hF : IsMinimalFaceOf ℝ C F) :
    F = linealitySpace ℝ C := by
  have hLinealityMinimal : IsMinimalFaceOf ℝ C (linealitySpace ℝ C) :=
    linealitySpace_isMinimalFaceOf_polyhedralCone hC
  rcases (is_polyhedral_cone_iff.mp hC) with ⟨m, A, hA⟩
  -- First, every nonempty extreme face contains the lineality space.
  have hlineality_subset : linealitySpace ℝ C ⊆ F :=
    linealitySpace_subset_of_nonempty_extreme_face hA hF.nonempty hF.isExtreme
  -- Then minimality of `F` forces the reverse inclusion against
  -- the minimal face `linealitySpace ℝ C`.
  have hF_subset : F ⊆ linealitySpace ℝ C := by
    exact IsMinimalFaceOf.minimal ℝ hF
      hLinealityMinimal.nonempty hLinealityMinimal.isExtreme hlineality_subset
  exact Set.Subset.antisymm hF_subset hlineality_subset

/-- The empty subset of `ℝ^k` is a rational polyhedron. -/
lemma is_rational_polyhedron_empty
    {k : ℕ} :
    is_rational_polyhedron (∅ : Set (Fin k → ℝ)) := by
  -- The inconsistent single inequality `0 ≤ -1` cuts out the empty set.
  refine ⟨1, 0, fun _ : Fin 1 ↦ (-1 : ℚ), ?_⟩
  ext x
  constructor
  · intro hx
    exact False.elim hx
  · intro hx
    have hx0 : (0 : ℝ) ≤ -1 := by
      simpa [primal_feasible_region] using hx 0
    linarith

/-- Every rational polyhedron is, in particular, a polyhedron. -/
lemma is_polyhedron_of_is_rational_polyhedron
    {k : ℕ} {Q : Set (Fin k → ℝ)}
    (hQ : is_rational_polyhedron Q) :
    is_polyhedron Q := by
  rcases hQ with ⟨m, A, b, rfl⟩
  -- Forget the coefficient field restriction and keep the same inequality system over `ℝ`.
  exact ⟨m, A.map (Rat.castHom ℝ), fun i ↦ (b i : ℝ), rfl⟩
