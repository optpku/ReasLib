/-
Source: https://github.com/openai/math
-/

/-
Adapted from the OpenAI Navier–Stokes formalization in openai/math at
adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0).
-/
module

public import ReasLib.Computability.PrimrecNat
public import ReasLib.Computability.Primrec.IntArithmetic
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Rat.Encodable
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Primitive-recursive rational arithmetic

Use Mathlib's encoding of a reduced numerator and positive denominator.
The instance retains the standard decoder, including rejection of invalid
pairs. Rational construction reduces by the gcd, so the arithmetic and
comparison rules below need no search for a representation.
-/

@[expose] public section
open Encodable

/-- The positive-denominator, coprimality test in rational decoding. -/
theorem Primrec.rat_reduced :
    PrimrecPred (fun p : ℤ × ℕ => 0 < p.2 ∧ p.1.natAbs.Coprime p.2) :=
  (Primrec.nat_lt.comp (.const 0) .snd).and
    (Primrec.nat_coprime.comp (Primrec.int_natAbs.comp .fst) .snd)

/-- Validate and encode a numerator-denominator pair in a single step. -/
theorem Primrec.rat_check :
    Primrec (fun p : ℤ × ℕ =>
      if 0 < p.2 ∧ p.1.natAbs.Coprime p.2 then some (encode p) else none) :=
  Primrec.ite Primrec.rat_reduced (Primrec.option_some.comp Primrec.encode) (.const none)

namespace Rat

theorem encode_eq (q : ℚ) : encode q = encode (q.num, q.den) := rfl

private theorem decode_encode_eq (n : ℕ) : encode (decode (α := ℚ) n) =
    encode ((decode (α := ℤ × ℕ) n).bind fun p =>
      if 0 < p.2 ∧ p.1.natAbs.Coprime p.2 then some (encode p) else none) := by
  simp only [Encodable.decode_ofEquiv, Encodable.decode_sigma_val,
    Encodable.decode_nat, Option.map_some, Option.bind_some, Option.map_map]
  simp only [Encodable.decode, Encodable.decodeSubtype, Option.bind_some]
  dsimp only [Equiv.symm_symm, Equiv.sigmaEquivProd, Equiv.coe_fn_mk, Function.comp_def]
  split_ifs with h <;>
    simp_all [Encodable.encode_ofEquiv, Encodable.Subtype.encode_eq, Nat.Coprime]
  split_ifs with hh
  · exact False.elim (h hh.1 hh.2)
  · rfl

namespace ReducedPair

/-- Use the reduced-pair encoding explicitly. This avoids changing
the unrelated enumeration by rank used by `Denumerable ℚ`. -/
scoped instance instPrimcodable : Primcodable ℚ :=
  { toEncodable := Rat.instEncodable
    prim := by
      have hb : Primrec (fun n : ℕ => (decode (α := ℤ × ℕ) n).bind fun p =>
          if 0 < p.2 ∧ p.1.natAbs.Coprime p.2 then some (encode p) else none) :=
        Primrec.option_bind Primrec.decode (Primrec.rat_check.comp Primrec.snd).to₂
      exact (Primrec.nat_iff.mp (Primrec.encode.comp hb)).of_eq (fun n => (decode_encode_eq n).symm) }

end ReducedPair
end Rat

open scoped Rat.ReducedPair
namespace Primrec

/-- The numerator and denominator together recover the encoded reduced pair. -/
theorem rat_num_den : Primrec (fun q : ℚ => (q.num, q.den)) :=
  Primrec.encode_iff.mp Primrec.encode

theorem rat_num : Primrec Rat.num := Primrec.fst.comp rat_num_den

theorem rat_den : Primrec Rat.den := Primrec.snd.comp rat_num_den

theorem rat_mk_iff {α : Type*} [Primcodable α] {f : α → ℚ} :
    Primrec f ↔ Primrec (fun a => (f a).num) ∧ Primrec (fun a => (f a).den) := by
  refine ⟨fun h => ⟨rat_num.comp h, rat_den.comp h⟩, fun h => ?_⟩
  have hp := Primrec.encode.comp (h.1.pair h.2)
  exact Primrec.encode_iff.mp hp

theorem rat_mk : Primrec₂ mkRat := by
  apply rat_mk_iff.mpr
  constructor
  · exact (Primrec.ite (Primrec.eq.comp .snd (.const 0)) (.const 0)
      (Primrec.int_ediv_nat.comp .fst (Primrec.nat_gcd.comp .snd (Primrec.int_natAbs.comp .fst)))).of_eq
        (fun p => (Rat.num_mkRat p.1 p.2).symm)
  · exact (Primrec.ite (Primrec.eq.comp .snd (.const 0)) (.const 1)
      (Primrec.nat_div.comp .snd (Primrec.nat_gcd.comp .snd (Primrec.int_natAbs.comp .fst)))).of_eq
        (fun p => (Rat.den_mkRat p.1 p.2).symm)

theorem rat_int : Primrec (fun z : ℤ => (z:ℚ)) :=
  rat_mk_iff.mpr ⟨.id,.const 1⟩

theorem rat_nat : Primrec (fun n : ℕ => (n:ℚ)) := rat_int.comp int_natCast

theorem rat_neg : Primrec (fun q : ℚ => -q) :=
  rat_mk_iff.mpr ⟨Primrec.int_neg.comp rat_num,rat_den⟩

theorem rat_add : Primrec₂ ((·+·) : ℚ → ℚ → ℚ) :=
  (rat_mk.comp (Primrec.int_add.comp
    (Primrec.int_mul.comp (rat_num.comp .fst) (int_natCast.comp (rat_den.comp .snd)))
    (Primrec.int_mul.comp (rat_num.comp .snd) (int_natCast.comp (rat_den.comp .fst))))
    (Primrec.nat_mul.comp (rat_den.comp .fst) (rat_den.comp .snd))).of_eq
      (fun p => (Rat.add_def' p.1 p.2).symm)

theorem rat_sub : Primrec₂ ((·-·) : ℚ → ℚ → ℚ) :=
  (rat_add.comp .fst (rat_neg.comp .snd)).of_eq (fun _ => (sub_eq_add_neg ..).symm)

theorem rat_mul : Primrec₂ ((·*·) : ℚ → ℚ → ℚ) :=
  (rat_mk.comp (Primrec.int_mul.comp (rat_num.comp .fst) (rat_num.comp .snd))
    (Primrec.nat_mul.comp (rat_den.comp .fst) (rat_den.comp .snd))).of_eq
      (fun p => by conv_rhs => rw [← Rat.mkRat_self p.1, ← Rat.mkRat_self p.2]
                   exact (Rat.mkRat_mul_mkRat ..).symm)

theorem rat_le : PrimrecRel ((·≤·) : ℚ → ℚ → Prop) :=
  (Primrec.int_le.comp
    (Primrec.int_mul.comp (rat_num.comp .fst) (int_natCast.comp (rat_den.comp .snd)))
    (Primrec.int_mul.comp (rat_num.comp .snd) (int_natCast.comp (rat_den.comp .fst)))).of_eq
      (fun p => (Rat.le_iff (a := p.1) (b := p.2)).symm)

theorem rat_lt : PrimrecRel ((·<·) : ℚ → ℚ → Prop) :=
  ((rat_le.comp .snd .fst).not).of_eq (fun _ => not_le)

theorem rat_abs : Primrec (fun q : ℚ => |q|) :=
  (Primrec.ite (rat_le.comp (.const 0) .id) .id rat_neg).of_eq
    (fun q => by by_cases h : 0 ≤ q
                 · simp [h,abs_of_nonneg h]
                 · simp [h,abs_of_neg (lt_of_not_ge h)])

theorem rat_divInt : Primrec₂ Rat.divInt := by
  have h := Primrec.int_casesOn (f := fun p : ℤ × ℤ => p.2)
    (g := fun p d => mkRat p.1 d) (h := fun p d => mkRat (-p.1) (d + 1)) .snd
    (rat_mk.comp (Primrec.fst.comp .fst) .snd).to₂
    (rat_mk.comp (Primrec.int_neg.comp (Primrec.fst.comp .fst)) (Primrec.succ.comp .snd)).to₂
  refine h.of_eq ?_
  rintro ⟨a, d⟩
  cases d with
  | ofNat n => rfl
  | negSucc n => exact (Rat.normalize_eq_mkRat (Nat.succ_ne_zero n)).symm

theorem rat_inv : Primrec (fun q : ℚ => q⁻¹) :=
  (rat_divInt.comp (int_natCast.comp rat_den) rat_num).of_eq (fun q => (Rat.inv_def q).symm)

theorem rat_div : Primrec₂ ((·/·) : ℚ → ℚ → ℚ) :=
  (rat_mul.comp .fst (rat_inv.comp .snd)).of_eq (fun _ => (div_eq_mul_inv ..).symm)

theorem rat_min : Primrec₂ ((min) : ℚ → ℚ → ℚ) :=
  (Primrec.ite rat_le .fst .snd).of_eq (fun _ => rfl)

theorem rat_max : Primrec₂ ((max) : ℚ → ℚ → ℚ) :=
  (Primrec.ite rat_le .snd .fst).of_eq (fun _ => rfl)

theorem rat_pow : Primrec₂ ((·^·) : ℚ → ℕ → ℚ) := by
  exact (Primrec.nat_rec (.const 1)
    (rat_mul.comp (Primrec.snd.comp .snd) .fst).to₂).of_eq
      (fun q n => by induction n with
        | zero => simp
        | succ n ih => simp_all [pow_succ])

theorem rat_floor : Primrec (fun q : ℚ => ⌊q⌋) :=
  (Primrec.int_ediv_nat.comp rat_num rat_den).of_eq (fun q => by
    change q.num / (q.den:ℤ) = q.floor
    exact (Rat.floor_def q).symm)

theorem rat_ceil : Primrec (fun q : ℚ => ⌈q⌉) :=
  (Primrec.int_neg.comp (rat_floor.comp rat_neg)).of_eq (fun q => by rw [Int.floor_neg, neg_neg])

theorem rat_natFloor : Primrec (fun q : ℚ => ⌊q⌋₊) :=
  (Primrec.int_toNat.comp rat_floor).of_eq Int.floor_toNat

theorem rat_natCeil : Primrec (fun q : ℚ => ⌈q⌉₊) :=
  (Primrec.int_toNat.comp rat_ceil).of_eq Int.ceil_toNat

theorem rat_sum_range {α : Type*} [Primcodable α] {g : α → ℕ → ℚ}
    (hg : Primrec₂ g) : Primrec₂ (fun a n => ∑ i ∈ Finset.range n, g a i) :=
  (Primrec.nat_rec (.const 0)
    (rat_add.comp (Primrec.snd.comp .snd)
      (hg.comp .fst (Primrec.fst.comp .snd))).to₂).of_eq
      (fun a n => by induction n with
        | zero => simp
        | succ n ih => simp [Finset.sum_range_succ,ih])

end Primrec
