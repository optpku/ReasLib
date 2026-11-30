module

public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Basic.Real.Basic
import Mathlib.Logic.Equiv.Set

@[expose] public section

namespace ReasLib

variable {I : Type} [Fintype I]

/-- The canonical `Fin`-coordinate linear equivalence `ℝ^I ≃ ℝ^(Fin |I|)`.
-/
noncomputable abbrev finCoordinateEquiv : (I → ℝ) ≃ₗ[ℝ] Fin (Fintype.card I) → ℝ :=
  LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin I).symm

/-- The canonical `Fin`-coordinate view of a subset of `ℝ^I`. -/
noncomputable def finCoordinateSet (P : Set (I → ℝ)) : Set (Fin (Fintype.card I) → ℝ) :=
  finCoordinateEquiv '' P

/-- Membership in `finCoordinateSet P` means that the inverse reindexing
of the point belongs to the original set `P`. -/
@[simp] theorem mem_finCoordinateSet_iff
    (P : Set (I → ℝ))
    (x : Fin (Fintype.card I) → ℝ) :
    x ∈ finCoordinateSet P ↔ finCoordinateEquiv.symm x ∈ P :=
  Set.mem_image_equiv (f := (finCoordinateEquiv (I := I)).toEquiv)

end ReasLib
