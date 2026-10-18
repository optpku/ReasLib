import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap14.Definition_14_1
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_cc01478f19b822be1eeeff8e





-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u

open scoped Gradient

section

variable {p : ℕ} {E : Fin p → Type u}

local notation "BlockSpace" => PiLp (2 : ENNReal) E

/- Definition 14.1 is `source-facing`: the source item names the mixed inner states `x^{k,i}`
attached to an explicit outer iterate sequence `x^k`.

Domain sampling shows the following owner split.
- `core/canonical`: `alternating_minimization_partial_state` from Algorithm 14.1 is the chapter
  owner for one Gauss-Seidel block replacement on the coordinate family;
- `bridge/view`: Chapter 11's `𝒰[i]` and its coordinate lemmas are the canonical additive
  singleton presentation of a one-block update in `PiLp 2 E`;
- `source-facing`: this file keeps the textbook family `x^{k,i}` itself, obtained by adjoining the
  initial state `x^k` to the successive canonical one-block replacements.

Accordingly, the primitive data here are only the iterate family `x`. The successor auxiliary
states are derived from the owner `alternating_minimization_partial_state`, while the additive
update formula is stated through the existing Chapter 11 block embedding API. -/

/-  Definition 14.1: for an outer iterate sequence `x^k` in the block product `PiLp 2 E`, the
auxiliary state `x^{k,i}` uses the new iterate `x^(k+1)` in blocks with index `< i` and the old
iterate `x^k` in the remaining blocks. -/

def recovered_0
    (x : ℕ → BlockSpace) (k : ℕ) (i : Fin (p + 1)) : BlockSpace :=
  WithLp.toLp 2 (fun j ↦ if j.castSucc < i then x (k + 1) j else x k j)

/-  The successor auxiliary state is the canonical Algorithm 14.1 mixed block state with the
active block set to the next iterate value. -/

example : @recovered_0 = @_root_.alternating_minimization_auxiliary_iterate := rfl
#print axioms recovered_0

@[simp] theorem recovered_1
    (x : ℕ → BlockSpace) (k : ℕ) (i : Fin p) :
    alternating_minimization_auxiliary_iterate x k i.succ =
      WithLp.toLp 2
        (alternating_minimization_partial_state
          (fun j ↦ x k j)
          (fun j ↦ x (k + 1) j)
          i
          (x (k + 1) i)) := by
  first
  | exact _root_.alternating_minimization_auxiliary_iterate_succ
  | exact _root_.alternating_minimization_auxiliary_iterate_succ (x := x) (k := k) (i := i)
  | solve | apply _root_.alternating_minimization_auxiliary_iterate_succ <;> assumption

#print axioms recovered_1

@[simp] theorem recovered_2
    (x : ℕ → BlockSpace) (k : ℕ) (i : Fin (p + 1)) (j : Fin p) :
    alternating_minimization_auxiliary_iterate x k i j =
      if j.castSucc < i then x (k + 1) j else x k j := by
  first
  | exact _root_.alternating_minimization_auxiliary_iterate_apply
  | exact _root_.alternating_minimization_auxiliary_iterate_apply (x := x) (k := k) (i := i) (j := j)
  | solve | apply _root_.alternating_minimization_auxiliary_iterate_apply <;> assumption

#print axioms recovered_2

@[simp] theorem recovered_3
    (x : ℕ → BlockSpace) (k : ℕ) :
    alternating_minimization_auxiliary_iterate x k 0 = x k := by
  first
  | exact _root_.alternating_minimization_auxiliary_iterate_zero
  | exact _root_.alternating_minimization_auxiliary_iterate_zero (x := x) (k := k)
  | solve | apply _root_.alternating_minimization_auxiliary_iterate_zero <;> assumption

#print axioms recovered_3

@[simp] theorem recovered_4
    (x : ℕ → BlockSpace) (k : ℕ) :
    alternating_minimization_auxiliary_iterate x k (Fin.last p) = x (k + 1) := by
  first
  | exact _root_.alternating_minimization_auxiliary_iterate_last
  | exact _root_.alternating_minimization_auxiliary_iterate_last (x := x) (k := k)
  | solve | apply _root_.alternating_minimization_auxiliary_iterate_last <;> assumption

#print axioms recovered_4
section

variable [∀ i, NormedAddCommGroup (E i)]

recall PiLp.single

/-  Passing from `x^{k,i-1}` to `x^{k,i}` updates exactly block `i` by the Chapter 11 block
embedding `𝒰[i]`. This is the Chapter 14 block-update surface
`x^{k,i} = x^{k,i-1} + 𝒰[i] (x_i^(k+1) - x_i^k)`. -/

theorem recovered_5
    (x : ℕ → BlockSpace) (k : ℕ) (i : Fin p) :
    alternating_minimization_auxiliary_iterate x k i.succ =
      alternating_minimization_auxiliary_iterate x k i.castSucc +
        𝒰[i] (x (k + 1) i - x k i) := by
  first
  | exact _root_.alternating_minimization_auxiliary_iterate_succ_eq_add_single
  | exact _root_.alternating_minimization_auxiliary_iterate_succ_eq_add_single (x := x) (k := k) (i := i)
  | solve | apply _root_.alternating_minimization_auxiliary_iterate_succ_eq_add_single <;> assumption

#print axioms recovered_5
end

end


end


end Recovery_F_cc01478f19b822be1eeeff8e
