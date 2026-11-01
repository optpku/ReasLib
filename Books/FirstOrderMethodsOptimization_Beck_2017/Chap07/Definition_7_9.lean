module

public import ReasLib.Analysis.FunctionSymmetry.AbsoluteSymmetry

@[expose] public section

open scoped Function

variable {n : ℕ}

#check (Function.descendingRearrangement : (Fin n → ℝ) → Fin n → ℝ)

#check (Function.descendingRearrangement_apply :
  ∀ (x : Fin n → ℝ) (i : Fin n),
    Function.descendingRearrangement x i = (((List.ofFn x).mergeSort (· ≥ ·)).getD i 0))

#check (Function.IsAbsolutelyPermutationSymmetric : ((Fin n → ℝ) → EReal) → Prop)

/- Definition 7.9: absolute permutation symmetry is properness together with invariance under
 decreasing rearrangement of the absolute coordinate values. -/
#check (Function.isAbsolutelyPermutationSymmetric_iff :
  ∀ (f : (Fin n → ℝ) → EReal),
    Function.IsAbsolutelyPermutationSymmetric f ↔
      (∀ x, f x ≠ ⊥) ∧ {x | f x < ⊤}.Nonempty ∧
        ∀ x : Fin n → ℝ, f x = f (|x|↓))

#check (Function.IsAbsolutelyPermutationSymmetric.zero_instance :
  Function.IsAbsolutelyPermutationSymmetric (fun _ : Fin n → ℝ ↦ (0 : EReal)))
