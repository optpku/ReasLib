/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Algebra.Field
public import Mathlib.Topology.Instances.Matrix

/-! # Matrix operations on continuous families

The parameter space is arbitrary. In particular, the set of parameters need
not be open, and the dimensions of the matrices may be zero. -/

public section

variable {X R m n : Type*} [TopologicalSpace X] [TopologicalSpace R] {s : Set X}

theorem continuousOn_matrix {A : X → Matrix m n R}
    (h : ∀ i j, ContinuousOn (fun x => A x i j) s) : ContinuousOn A s :=
  continuousOn_iff_continuous_domRestrict.mpr
    (continuous_matrix fun i j => (h i j).domRestrict)

theorem ContinuousOn.matrix_elem {A : X → Matrix m n R}
    (h : ContinuousOn A s) (i : m) (j : n) :
    ContinuousOn (fun x => A x i j) s :=
  (continuous_id.matrix_elem i j).comp_continuousOn h

variable [Fintype n] [DecidableEq n] {A : X → Matrix n n R}

theorem ContinuousOn.matrix_det [CommRing R] [IsTopologicalRing R]
    (h : ContinuousOn A s) : ContinuousOn (fun x => (A x).det) s :=
  continuous_id.matrix_det.comp_continuousOn h

theorem ContinuousOn.matrix_adjugate [CommRing R] [IsTopologicalRing R]
    (h : ContinuousOn A s) : ContinuousOn (fun x => (A x).adjugate) s :=
  continuous_id.matrix_adjugate.comp_continuousOn h

theorem ContinuousOn.matrix_inv [Field R] [IsTopologicalDivisionRing R]
    (h : ContinuousOn A s) (hu : ∀ x ∈ s, (A x).det ≠ 0) :
    ContinuousOn (fun x => (A x)⁻¹) s := by
  intro x hx
  have hdet : ContinuousAt Ring.inverse (A x).det := by
    simp_rw [show (Ring.inverse : R → R) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ (hu x hx)
  exact (continuousAt_matrix_inv (A x) hdet).comp_continuousWithinAt (h x hx)
