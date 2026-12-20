/-
Source: https://github.com/openai/math
-/

/-
Adapted from the OpenAI Navier–Stokes formalization in openai/math at
adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0).
-/
module

public import ReasLib.Computability.Primrec.Rat
public import Mathlib.Computability.Partrec
public import Mathlib.Tactic.FunProp

/-!
# `fun_prop` rules for primitive recursion

Binary operations are normally stated with `Primrec₂`. A paired argument
lets `fun_prop` use them with projections and composition. The same rules
apply to `Computable` expressions via `Primrec.to_comp`.
-/

@[expose] public section
open scoped Rat.ReducedPair

attribute [fun_prop] Primrec PrimrecPred Computable
attribute [fun_prop] Primrec.id Primrec.const Primrec.comp Primrec.fst Primrec.snd
  Primrec.pair Primrec.encode Primrec.decode Primrec.option_some Primrec.unpair
  Primrec.succ Primrec.pred Primrec.ite PrimrecPred.comp PrimrecPred.not PrimrecPred.and
  PrimrecPred.or Computable.id Computable.const Computable.comp Computable.fst Computable.snd
  Computable.pair Computable.encode Computable.decode Computable.option_some
attribute [fun_prop] Primrec.int_natCast Primrec.int_negSucc Primrec.int_natAbs
  Primrec.int_toNat Primrec.int_neg Primrec.nat_factorial Primrec.to_comp
  Primrec.rat_int Primrec.rat_nat Primrec.rat_num Primrec.rat_den Primrec.rat_abs
  Primrec.rat_inv Primrec.rat_neg Primrec.rat_floor Primrec.rat_ceil
  Primrec.rat_natFloor Primrec.rat_natCeil

namespace Primrec

@[fun_prop] theorem nat_add_pair : Primrec (fun p : ℕ × ℕ => p.1 + p.2) :=
  Primrec.nat_add

@[fun_prop] theorem nat_sub_pair : Primrec (fun p : ℕ × ℕ => p.1 - p.2) :=
  Primrec.nat_sub

@[fun_prop] theorem nat_mul_pair : Primrec (fun p : ℕ × ℕ => p.1 * p.2) :=
  Primrec.nat_mul

@[fun_prop] theorem nat_pow_pair : Primrec (fun p : ℕ × ℕ => p.1 ^ p.2) :=
  Primrec.nat_pow

@[fun_prop] theorem nat_div_pair : Primrec (fun p : ℕ × ℕ => p.1 / p.2) :=
  Primrec.nat_div

@[fun_prop] theorem nat_mod_pair : Primrec (fun p : ℕ × ℕ => p.1 % p.2) :=
  Primrec.nat_mod

@[fun_prop] theorem nat_min_pair : Primrec (fun p : ℕ × ℕ => min p.1 p.2) :=
  Primrec.nat_min

@[fun_prop] theorem nat_max_pair : Primrec (fun p : ℕ × ℕ => max p.1 p.2) :=
  Primrec.nat_max

@[fun_prop] theorem nat_gcd_pair : Primrec (fun p : ℕ × ℕ => Nat.gcd p.1 p.2) :=
  Primrec.nat_gcd

@[fun_prop] theorem nat_le_pair : PrimrecPred (fun p : ℕ × ℕ => p.1 ≤ p.2) :=
  Primrec.nat_le

@[fun_prop] theorem nat_lt_pair : PrimrecPred (fun p : ℕ × ℕ => p.1 < p.2) :=
  Primrec.nat_lt

@[fun_prop] theorem int_add_pair : Primrec (fun p : ℤ × ℤ => p.1 + p.2) :=
  Primrec.int_add

@[fun_prop] theorem int_sub_pair : Primrec (fun p : ℤ × ℤ => p.1 - p.2) :=
  Primrec.int_sub

@[fun_prop] theorem int_mul_pair : Primrec (fun p : ℤ × ℤ => p.1 * p.2) :=
  Primrec.int_mul

@[fun_prop] theorem int_le_pair : PrimrecPred (fun p : ℤ × ℤ => p.1 ≤ p.2) :=
  Primrec.int_le

@[fun_prop] theorem int_lt_pair : PrimrecPred (fun p : ℤ × ℤ => p.1 < p.2) :=
  Primrec.int_lt

@[fun_prop] theorem int_ediv_pair : Primrec (fun p : ℤ × ℤ => p.1 / p.2) :=
  Primrec.int_ediv

@[fun_prop] theorem rat_add_pair : Primrec (fun p : ℚ × ℚ => p.1 + p.2) :=
  Primrec.rat_add

@[fun_prop] theorem rat_sub_pair : Primrec (fun p : ℚ × ℚ => p.1 - p.2) :=
  Primrec.rat_sub

@[fun_prop] theorem rat_mul_pair : Primrec (fun p : ℚ × ℚ => p.1 * p.2) :=
  Primrec.rat_mul

@[fun_prop] theorem rat_div_pair : Primrec (fun p : ℚ × ℚ => p.1 / p.2) :=
  Primrec.rat_div

@[fun_prop] theorem rat_min_pair : Primrec (fun p : ℚ × ℚ => min p.1 p.2) :=
  Primrec.rat_min

@[fun_prop] theorem rat_max_pair : Primrec (fun p : ℚ × ℚ => max p.1 p.2) :=
  Primrec.rat_max

@[fun_prop] theorem rat_pow_pair : Primrec (fun p : ℚ × ℕ => p.1 ^ p.2) :=
  Primrec.rat_pow

@[fun_prop] theorem rat_le_pair : PrimrecPred (fun p : ℚ × ℚ => p.1 ≤ p.2) :=
  Primrec.rat_le

@[fun_prop] theorem rat_lt_pair : PrimrecPred (fun p : ℚ × ℚ => p.1 < p.2) :=
  Primrec.rat_lt

@[fun_prop] theorem int_subNat_pair : Primrec (fun p : ℕ × ℕ => (p.1 : ℤ) - p.2) :=
  Primrec.int_subNat

@[fun_prop] theorem eq_pair {α : Type*} [Primcodable α] :
    PrimrecPred (fun p : α × α => p.1 = p.2) := Primrec.eq

@[fun_prop] theorem rat_mk_pair : Primrec (fun p : ℤ × ℕ => mkRat p.1 p.2) :=
  Primrec.rat_mk

@[fun_prop] theorem rat_divInt_pair : Primrec (fun p : ℤ × ℤ => Rat.divInt p.1 p.2) :=
  Primrec.rat_divInt

end Primrec
