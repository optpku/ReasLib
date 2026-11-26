module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Real.Basic

@[expose] public section

/-- On functions with a constant module codomain, forward reindexing evaluates the original
function at the inverse image of the index. -/
@[simp] lemma piCongrLeft_apply_const {R M ι ι' : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (e : ι' ≃ ι) (f : ι' → M) (i : ι) :
    LinearEquiv.piCongrLeft (R := R) (φ := fun _ : ι => M) e f i = f (e.symm i) := by
  simp [LinearEquiv.piCongrLeft, LinearEquiv.piCongrLeft']

/-- The inverse reindexing of functions with a constant module codomain evaluates the original
function at the forward image of the index. -/
@[simp] lemma piCongrLeft_symm_apply_const {R M ι ι' : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (e : ι' ≃ ι) (f : ι → M) (i : ι') :
    (LinearEquiv.piCongrLeft (R := R) (φ := fun _ : ι => M) e).symm f i = f (e i) := by
  simp [LinearEquiv.piCongrLeft, LinearEquiv.piCongrLeft']

open scoped BigOperators

/-- A real linear functional on a finite coordinate space is the sum of the
coordinates multiplied by its values on the standard basis vectors. -/
lemma LinearMap.pi_apply_eq_sum_mul_univ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : (ι → ℝ) →ₗ[ℝ] ℝ) (x : ι → ℝ) :
    A x = ∑ i, x i * A (fun j => if j = i then 1 else 0) := by
  simpa only [smul_eq_mul, eq_comm] using A.pi_apply_eq_sum_univ x

section SupportRestriction

variable {V : Type}

/-- The vectors supported on `S` are those that vanish on every coordinate outside `S`. -/
def zero_outside (S : Finset V) : Set (V → ℝ) :=
  {x | ∀ v, v ∉ S → x v = 0}

/-- Membership in `zero_outside S` means that all coordinates outside `S` vanish. -/
theorem mem_zero_outside_iff
    (S : Finset V) (x : V → ℝ) :
    x ∈ zero_outside S ↔ ∀ v, v ∉ S → x v = 0 :=
  Iff.rfl

end SupportRestriction
