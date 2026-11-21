module

public import Init

universe u v

@[expose] public section

/-- A problem packages an input type together with a dependent family of acceptable answers. -/
structure Problem where
  input : Type u
  answer : input → Type v

namespace Problem

/-- Build a problem from an input type and its dependent answer family. -/
def ofAnswerFamily (input : Type u) (answer : input → Type v) : Problem :=
  { input := input
    answer := answer }

/-- The admissible inputs of a problem. -/
abbrev instanceOf (P : Problem) : Type u := P.input

/-- The acceptable answers associated to each admissible input. -/
abbrev answers (P : Problem) : P.instanceOf → Type v := P.answer

/-- The input field of a problem built by `ofAnswerFamily`. -/
@[simp] theorem ofAnswerFamily_input
    (input : Type u)
    (answer : input → Type v) :
    (Problem.ofAnswerFamily input answer).input = input := rfl

/-- The `instanceOf` view is definitionally the input field. -/
@[simp] theorem instanceOf_def (P : Problem) :
    P.instanceOf = P.input := rfl

/-- The `answers` view is definitionally the answer family field. -/
@[simp] theorem answers_def (P : Problem) :
    P.answers = P.answer := rfl

end Problem

end
