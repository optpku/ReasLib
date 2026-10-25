module

public import ReasLib.Analysis.Convex.Conjugate.Affine

@[expose] public section

universe u v

/- Theorem 4.4: adding a finite real constant commutes with an indexed extended-real supremum,
including an empty index type. -/
#check (iSup_addRightEReal : ∀ {ι : Sort*} (K : ℝ) (h : ι → EReal),
    (⨆ i, h i + (K : EReal)) = (⨆ i, h i) + K)

section

variable {V : Type u} {E : Type v}
variable [AddCommGroup V] [Module ℝ V]
variable [AddCommGroup E] [Module ℝ E]
variable (a : V) (A : V ≃ₗ[ℝ] E) (core : E → EReal)
variable (f : E → EReal) (b y : Module.Dual ℝ V) (c : ℝ)

/- Theorem 4.4: the affine substitution `x ↦ A (x - a)` transports the supremum from `V` to `E`.
This is the canonical equivalence reindexing identity. -/
#check (Equiv.iSup_comp (g := core) ((Equiv.subRight a).trans A.toEquiv) :
    (⨆ x : V, core (A (x - a))) = ⨆ z : E, core z)

/- The integrand normalization is preserved privately as
`affineChangeIntegrand_eq_core_addConstant` in the imported owner. For every `x : V`,
`(y x : EReal) - (f (A (x - a)) + (b x : EReal) + (c : EReal))` equals
`(((A.dualMap.symm (y - b)) (A (x - a)) : ℝ) : EReal) - f (A (x - a)) +
  ((y a - c - b a : ℝ) : EReal)`, including infinite values of `f`. -/

/- Theorem 4.4: for `g(x) = f (A (x - a)) + ⟨b, x⟩ + c`, the conjugate `g*` is the conjugate of
`f` at the inverse transpose `A.dualMap.symm (y - b)`, shifted by `y a - c - b a`.
This is formula (4.13), with algebraic duals and no topological assumptions. -/
#check (conjugate_function_affine_change_of_variables f A a b c :
    conjugate_function (fun x : V ↦ f (A (x - a)) + (b x : EReal) + (c : EReal)) =
      fun y ↦
        conjugate_function f (A.dualMap.symm (y - b)) +
          ((y a - c - b a : ℝ) : EReal))

/- Theorem 4.4: evaluating the affine conjugate formula (4.13) at an arbitrary algebraic dual
vector gives its pointwise form. -/
#check (conjugate_function_affine_change_of_variables_apply f A a b y c :
    conjugate_function (fun x : V ↦ f (A (x - a)) + (b x : EReal) + (c : EReal)) y =
      conjugate_function f (A.dualMap.symm (y - b)) +
        ((y a - c - b a : ℝ) : EReal))

end
