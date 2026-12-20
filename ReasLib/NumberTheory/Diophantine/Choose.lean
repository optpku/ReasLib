/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.NumberTheory.Diophantine.Exponential
public import ReasLib.NumberTheory.Nat.ChooseDigit
public import ReasLib.NumberTheory.Nat.ChooseParity

/-!
# Binomial coefficients and binary submasks in exponential Diophantine arithmetic

This module encodes binomial coefficients as digits of exponential terms and derives
exponential Diophantine descriptions of their graphs and the binary submask relation.
-/

@[expose] public section

namespace Hilbert10

variable {α : Type}

namespace ExpTerm

/-- The base used to read binomial coefficients off as digits: `2 ^ (n + 1)`. -/
def chooseBase (n : ExpTerm α) : ExpTerm α := .pow (.const 2) (.add n (.const 1))

/-- The exponential term whose value is the binomial coefficient `n.choose k`. -/
def chooseTerm (n k : ExpTerm α) : ExpTerm α :=
  .mod (.div (.pow (.add (chooseBase n) (.const 1)) n) (.pow (chooseBase n) k)) (chooseBase n)

/-- Evaluation of `chooseTerm` gives the binomial coefficient for all natural inputs. -/
@[simp] theorem eval_chooseTerm (n k : ExpTerm α) (v : α → ℕ) :
    (chooseTerm n k).eval v = (n.eval v).choose (k.eval v) := by
  simp only [chooseTerm, chooseBase, eval]
  exact (Nat.choose_eq_baseDigit (n.eval v) (k.eval v)).symm

end ExpTerm

namespace ExpDioph

/-- The graph of the binomial coefficient function on exponential terms is exponential Diophantine. -/
theorem of_choose (n k r : ExpTerm α) :
    ExpDioph {v : α → ℕ | (n.eval v).choose (k.eval v) = r.eval v} := by
  refine (of_eq (s := ExpTerm.chooseTerm n k) (t := r)).congr fun v => ?_
  simp [Set.mem_ofPred_eq]

/-- The binary submask relation on evaluated exponential terms is exponential Diophantine. -/
theorem of_isBinarySubmask (a b : ExpTerm α) :
    ExpDioph {v : α → ℕ | Nat.IsBinarySubmask (a.eval v) (b.eval v)} := by
  refine (of_eq (s := .mod (ExpTerm.chooseTerm b a) (.const 2)) (t := .const 1)).congr fun v => ?_
  simp only [Set.mem_ofPred_eq, ExpTerm.eval, ExpTerm.eval_chooseTerm]
  rw [Nat.isBinarySubmask_iff_odd_choose, Nat.odd_iff]

end ExpDioph

end Hilbert10
