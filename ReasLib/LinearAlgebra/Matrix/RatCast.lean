module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Basic.Real.Basic

set_option backward.isDefEq.respectTransparency false

public section

/-- A finite real matrix whose entries are rational casts is the entrywise cast of a
rational matrix of the same size. -/
lemma matrix_eq_rat_cast_of_entrywise_rational
    {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : ∀ i j, ∃ q : ℚ, A i j = (q : ℝ)) :
    ∃ Aℚ : Matrix (Fin m) (Fin n) ℚ, A = Aℚ.map (Rat.castHom ℝ) := by
  classical
  let Aℚ : Matrix (Fin m) (Fin n) ℚ := fun i j ↦ Classical.choose (hA i j)
  -- Choose the rational witness entrywise and then reassemble the matrix by extensionality.
  refine ⟨Aℚ, ?_⟩
  ext i j
  simpa [Aℚ] using Classical.choose_spec (hA i j)
