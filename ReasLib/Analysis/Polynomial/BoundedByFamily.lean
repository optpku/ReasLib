module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Real.Basic

@[expose] public section

universe u v

namespace Function

/-- A real-valued function is polynomially bounded by a finite family when a real
multivariate polynomial in that family pointwise dominates it. -/
def PolynomiallyBoundedByFamily {S : Type u} {t : ℕ} (f : S → ℝ)
    (g : Fin t → S → ℝ) : Prop :=
  ∃ φ : MvPolynomial (Fin t) ℝ, ∀ s, f s ≤ MvPolynomial.eval (fun i ↦ g i s) φ

/-- The polynomial witness and pointwise domination condition are the definition
of `f.PolynomiallyBoundedByFamily g`. -/
theorem polynomiallyBoundedByFamily_iff {S : Type u} {t : ℕ} {f : S → ℝ}
    {g : Fin t → S → ℝ} :
    f.PolynomiallyBoundedByFamily g ↔
      ∃ φ : MvPolynomial (Fin t) ℝ, ∀ s, f s ≤ MvPolynomial.eval (fun i ↦ g i s) φ :=
  Iff.rfl

namespace PolynomiallyBoundedByFamily

/-- Precomposition by a map preserves polynomial boundedness by the transported
family of controlling functions. -/
theorem comp_right {S : Type u} {T : Type v} {t : ℕ} {f : S → ℝ}
    {g : Fin t → S → ℝ} (hfg : f.PolynomiallyBoundedByFamily g) (u : T → S) :
    (f ∘ u).PolynomiallyBoundedByFamily (fun i ↦ g i ∘ u) := by
  rcases hfg with ⟨φ, hφ⟩
  exact ⟨φ, fun s ↦ hφ (u s)⟩

end PolynomiallyBoundedByFamily

end Function

end
