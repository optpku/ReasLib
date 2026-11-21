module

public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Logic.Equiv.Set

public section

/-- A linear equivalence maps a set onto its target exactly when its inverse maps the target back. -/
theorem linearEquiv_image_eq_comm
    {R : Type*} [Semiring R]
    {E F : Type*} [AddCommMonoid E] [Module R E] [AddCommMonoid F] [Module R F]
    {P : Set E} {Q : Set F} :
    (∃ e : E ≃ₗ[R] F, e '' P = Q) ↔
      ∃ e : F ≃ₗ[R] E, e '' Q = P := by
  constructor
  · rintro ⟨e, hPQ⟩
    exact ⟨e.symm, (e.toEquiv.eq_image_iff_symm_image_eq P Q).1 hPQ.symm⟩
  · rintro ⟨e, hQP⟩
    exact ⟨e.symm, (e.toEquiv.eq_image_iff_symm_image_eq Q P).1 hQP.symm⟩


end
