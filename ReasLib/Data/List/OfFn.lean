/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.List.OfFn

/-!
# Lists tabulated by finite functions

Zipping two tabulated lists with a binary operation gives the tabulation of
the pointwise operation. For a rectangular family of entries, equality of the
nested list tabulations implies equality of the lists of row functions.
-/

public section

namespace List

/-- Zipping two lists tabulated on the same finite index set tabulates the pointwise
binary operation on the two functions. -/
theorem zipWith_ofFn {α β γ : Type*} {n : ℕ} (op : α → β → γ)
    (f : Fin n → α) (g : Fin n → β) :
    zipWith op (ofFn f) (ofFn g) = ofFn (fun j => op (f j) (g j)) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_zipWith, List.getElem_ofFn]

/-- Equality of the nested lists of entries implies equality of the lists of finite row
functions, without requiring decidable equality on the row functions. -/
theorem ofFn_eq_of_nested_ofFn_eq {α : Type*} {m n : ℕ} (f g : Fin m → Fin n → α)
    (h : ofFn (fun i => ofFn (f i)) = ofFn (fun i => ofFn (g i))) :
    ofFn f = ofFn g := by
  apply ofFn_inj.mpr
  funext i
  exact ofFn_inj.mp (congrFun (ofFn_inj.mp h) i)

end List
