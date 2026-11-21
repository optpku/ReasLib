module

public import ReasLib.NumberTheory.Hilbert10.PolynomialCodeExistence
public import ReasLib.NumberTheory.Diophantine.MvPolynomial

@[expose] public section

namespace Hilbert10

namespace PolynomialCode

open MvPolynomial

variable {n m : ℕ}

/-- If a polynomial represents a relation, some code has that relation as its natural-root
condition, with inputs in the first `n` slots and witnesses in the next `m`. -/
theorem exists_code_representsNat {R : (Fin n → ℕ) → Prop}
    {p : MvPolynomial (Fin n ⊕ Fin m) ℤ} (hp : RepresentsNat p R) :
    ∃ q : PolynomialCode, q.arity ≤ n + m ∧
      ∀ x : Fin n → ℕ, R x ↔ ∃ y : Fin m → ℕ, q.eval (List.ofFn x ++ List.ofFn y) = 0 := by
  obtain ⟨q, harity, hden⟩ := exists_code p
  refine ⟨q, harity, fun x => ?_⟩
  rw [hp x]
  exact exists_congr fun y => by rw [eval_exists_code hden x y]

end PolynomialCode

end Hilbert10
