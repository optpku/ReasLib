module

public import Mathlib.Data.List.OfFn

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
