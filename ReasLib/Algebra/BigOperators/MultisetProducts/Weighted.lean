/-
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, Terence Tao, sendov
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import ReasLib.Algebra.BigOperators.MultisetProducts

/-!
# Weighted multiset erasure products

Each summand weights the product obtained by erasing one occurrence. The cons rule
separates the head contribution, and unit weights recover the ordinary erasure sum.
-/

public section

namespace Multiset

variable {R : Type*} [CommSemiring R]
variable {α : Type*}

open scoped Classical in
/-- Sum over the occurrences of `s` of the weight `g` at that occurrence times the
product of `f` over the remaining occurrences. -/
@[expose] noncomputable def sumEraseProdWeighted (s : Multiset α) (g f : α → R) : R :=
  (s.map (fun j => g j * ((s.erase j).map f).prod)).sum

/-- The weighted erasure sum of an empty multiset is zero. -/
@[simp] theorem sumEraseProdWeighted_zero (g f : α → R) :
    sumEraseProdWeighted 0 g f = 0 := by
  simp [sumEraseProdWeighted]

open scoped Classical in
/-- Erasing the head contributes its weight times the tail product. Erasing any
tail occurrence contributes its weighted tail product multiplied by the head factor. -/
theorem sumEraseProdWeighted_cons (v : α) (t : Multiset α) (g f : α → R) :
    sumEraseProdWeighted (v ::ₘ t) g f =
      g v * (t.map f).prod + f v * sumEraseProdWeighted t g f := by
  simp only [sumEraseProdWeighted, Multiset.map_cons, Multiset.sum_cons, Multiset.erase_cons_head]
  congr 1
  rw [← Multiset.sum_map_mul_left]
  refine congrArg Multiset.sum (Multiset.map_congr rfl ?_)
  intro j hj
  rw [Multiset.erase_cons_tail_of_mem hj, Multiset.map_cons, Multiset.prod_cons]
  ac_rfl

/-- Unit weights give the ordinary erasure sum on the multiset mapped by `f`,
including when distinct labels have the same image. -/
theorem sumEraseProdWeighted_one (s : Multiset α) (f : α → R) :
    sumEraseProdWeighted s (fun _ => 1) f = sumEraseProd (s.map f) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons v t ih =>
    rw [sumEraseProdWeighted_cons, one_mul, map_cons, sumEraseProd_cons, ih]

end Multiset
