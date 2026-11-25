module

public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Matrix.Mul

@[expose] public section

/-- The infimum of the values of `φ` at points mapped to `q` by `u`.
The infimum of an empty fiber is the top element. -/
def fiberInfimum {X Y L : Type*} [CompleteLattice L]
    (u : X → Y) (φ : X → L) (q : Y) : L :=
  sInf {r | ∃ x, u x = q ∧ r = φ x}

/-- The fiber infimum is the infimum of the set of objective values on the fiber. -/
theorem fiberInfimum_apply {X Y L : Type*} [CompleteLattice L]
    (u : X → Y) (φ : X → L) (q : Y) :
    fiberInfimum u φ q = sInf {r | ∃ x, u x = q ∧ r = φ x} :=
  rfl

/-- The objective value of any point in the fiber bounds its infimum from above. -/
theorem fiberInfimum_le_of_eq {X Y L : Type*} [CompleteLattice L]
    (u : X → Y) (φ : X → L) {x : X} {q : Y} (hx : u x = q) :
    fiberInfimum u φ q ≤ φ x :=
  sInf_le ⟨x, hx, rfl⟩

namespace ADMM.ImageReduction

/-- The extended-real infimum of a function over a matrix fiber. -/
noncomputable def fiberInf {n m : ℕ} (φ : (Fin n → ℝ) → EReal)
    (L : Matrix (Fin m) (Fin n) ℝ) (q : Fin m → ℝ) : EReal :=
  fiberInfimum L.mulVec φ q

/-- Evaluation of a fiber infimum by its defining set of attained values. -/
theorem fiberInf_apply {n m : ℕ} (φ : (Fin n → ℝ) → EReal)
    (L : Matrix (Fin m) (Fin n) ℝ) (q : Fin m → ℝ) :
    fiberInf φ L q = sInf {r | ∃ x, L.mulVec x = q ∧ r = φ x} := by
  -- Unfolding the named fiber infimum exposes exactly the displayed set.
  rfl

/-- A fiber infimum is bounded above by the value at every displayed point of
the fiber. -/
theorem fiberInf_le_of_mulVec_eq {n m : ℕ} (φ : (Fin n → ℝ) → EReal)
    (L : Matrix (Fin m) (Fin n) ℝ) {x : Fin n → ℝ} {q : Fin m → ℝ}
    (hx : L.mulVec x = q) :
    fiberInf φ L q ≤ φ x :=
  fiberInfimum_le_of_eq L.mulVec φ hx

/-- The extended-real infimum of a function over the affine matrix fiber
`L.mulVec x - b = v`. -/
noncomputable def shiftedFiberInf {n m : ℕ} (φ : (Fin n → ℝ) → EReal)
    (L : Matrix (Fin m) (Fin n) ℝ) (b v : Fin m → ℝ) : EReal :=
  fiberInfimum (fun x ↦ L.mulVec x - b) φ v

/-- Evaluation of an affine-fiber infimum by its defining set of attained values. -/
theorem shiftedFiberInf_apply {n m : ℕ} (φ : (Fin n → ℝ) → EReal)
    (L : Matrix (Fin m) (Fin n) ℝ) (b v : Fin m → ℝ) :
    shiftedFiberInf φ L b v =
      sInf {r | ∃ x, L.mulVec x - b = v ∧ r = φ x} := by
  -- Unfolding the affine-fiber infimum exposes the same defining set.
  rfl

/-- The affine fiber construction with zero shift is the ordinary matrix
fiber construction. -/
lemma shiftedFiberInf_zero {n m : ℕ} (φ : (Fin n → ℝ) → EReal)
    (L : Matrix (Fin m) (Fin n) ℝ) (q : Fin m → ℝ) :
    shiftedFiberInf φ L 0 q = fiberInf φ L q := by
  rw [shiftedFiberInf_apply, fiberInf_apply]
  congr 1
  ext r
  simp only [Set.mem_setOf_eq, sub_zero]

end ADMM.ImageReduction
