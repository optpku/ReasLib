/- Adapted from openai/math, lean/OAI/MathematicalPhysics/RapidForcing/ArithmeticAutomation.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
import ReasLib.Analysis.FluidMechanics.NavierStokes.Support.MathematicalPhysics.RapidForcing.IntegerPrimrec
import ReasLib.Computability.PrimrecNat

namespace OAI

section

open Encodable Denumerable
namespace RapidForcing.EffectiveArithmetic

attribute [fun_prop] Primrec PrimrecPred Computable
attribute [fun_prop] Primrec.id Primrec.const Primrec.comp Primrec.fst Primrec.snd
  Primrec.pair Primrec.encode Primrec.decode Primrec.option_some Primrec.unpair
  Primrec.succ Primrec.pred Primrec.ite PrimrecPred.comp PrimrecPred.not PrimrecPred.and
  PrimrecPred.or Computable.id Computable.const Computable.comp Computable.fst Computable.snd
  Computable.pair Computable.encode Computable.decode Computable.option_some
attribute [fun_prop] primrec_int_ofNat primrec_int_negSucc primrec_int_natAbs
  primrec_int_toNat primrec_int_neg

@[fun_prop] lemma primrec_int_cast : Primrec (fun n : ℕ => (n : ℤ)) := primrec_int_ofNat

@[fun_prop] lemma primrec_nat_add : Primrec (fun p : ℕ × ℕ => p.1 + p.2) := Primrec.nat_add
@[fun_prop] lemma primrec_nat_sub : Primrec (fun p : ℕ × ℕ => p.1 - p.2) := Primrec.nat_sub
@[fun_prop] lemma primrec_nat_mul : Primrec (fun p : ℕ × ℕ => p.1 * p.2) := Primrec.nat_mul
@[fun_prop] lemma primrec_nat_div : Primrec (fun p : ℕ × ℕ => p.1 / p.2) := Primrec.nat_div
@[fun_prop] lemma primrec_nat_mod : Primrec (fun p : ℕ × ℕ => p.1 % p.2) := Primrec.nat_mod
@[fun_prop] lemma primrec_nat_max : Primrec (fun p : ℕ × ℕ => max p.1 p.2) := Primrec.nat_max
@[fun_prop] lemma primrec_nat_min : Primrec (fun p : ℕ × ℕ => min p.1 p.2) := Primrec.nat_min
@[fun_prop] lemma primrec_nat_le : PrimrecPred (fun p : ℕ × ℕ => p.1 ≤ p.2) := Primrec.nat_le
@[fun_prop] lemma primrec_nat_lt : PrimrecPred (fun p : ℕ × ℕ => p.1 < p.2) := Primrec.nat_lt
@[fun_prop] lemma primrec_eq {A : Type} [Primcodable A] :
    PrimrecPred (fun p : A × A => p.1 = p.2) := Primrec.eq

@[fun_prop] lemma primrec_nat_pow : Primrec (fun p : ℕ × ℕ => p.1 ^ p.2) :=
  Primrec.nat_pow

@[fun_prop] lemma primrec_factorial : Primrec Nat.factorial :=
  Primrec.nat_factorial

@[fun_prop] lemma primrec_int_subNat : Primrec (fun p : ℕ × ℕ => (p.1 : ℤ) - p.2) := by
  have h : Primrec (fun p : ℕ × ℕ => if p.2 ≤ p.1 then Int.ofNat (p.1 - p.2)
      else - Int.ofNat (p.2 - p.1)) := by fun_prop
  exact h.of_eq (fun p => by split_ifs <;>
    simp only [Int.ofNat_eq_natCast] <;> omega)

lemma int_difference_parts (z : ℤ) : (z.toNat : ℤ) - (-z).toNat = z := by omega

@[fun_prop] lemma primrec_int_add : Primrec (fun p : ℤ × ℤ => p.1 + p.2) := by
  have h : Primrec (fun p : ℤ × ℤ =>
      ((p.1.toNat + p.2.toNat : ℕ) : ℤ) - ((-p.1).toNat + (-p.2).toNat : ℕ)) :=
    primrec_int_subNat.comp (show Primrec (fun p : ℤ × ℤ =>
      (p.1.toNat + p.2.toNat, (-p.1).toNat + (-p.2).toNat)) by fun_prop)
  exact h.of_eq (fun p => by omega)

@[fun_prop] lemma primrec_int_sub : Primrec (fun p : ℤ × ℤ => p.1 - p.2) := by
  simpa [sub_eq_add_neg] using (show Primrec (fun p : ℤ × ℤ => p.1 + -p.2) by fun_prop)

@[fun_prop] lemma primrec_int_mul : Primrec (fun p : ℤ × ℤ => p.1 * p.2) := by
  have h : Primrec (fun p : ℤ × ℤ =>
    ((p.1.toNat * p.2.toNat + (-p.1).toNat * (-p.2).toNat : ℕ) : ℤ) -
      ((p.1.toNat * (-p.2).toNat + (-p.1).toNat * p.2.toNat : ℕ) : ℤ)) := by fun_prop
  apply h.of_eq
  intro p
  push_cast
  conv_rhs => rw [← int_difference_parts p.1, ← int_difference_parts p.2]
  ring

@[fun_prop] lemma primrec_int_le : PrimrecPred (fun p : ℤ × ℤ => p.1 ≤ p.2) := by
  have h : PrimrecPred (fun p : ℤ × ℤ =>
    p.1.toNat + (-p.2).toNat ≤ p.2.toNat + (-p.1).toNat) := by fun_prop
  exact h.of_eq (fun p => by omega)

@[fun_prop] lemma primrec_int_lt : PrimrecPred (fun p : ℤ × ℤ => p.1 < p.2) := by
  exact (PrimrecPred.not (primrec_int_le.comp (Primrec.snd.pair Primrec.fst))).of_eq
    (fun p => not_le)

@[fun_prop] lemma primrec_nat_gcd : Primrec (fun p : ℕ × ℕ => p.1.gcd p.2) :=
  Primrec.nat_gcd

end RapidForcing.EffectiveArithmetic

end

end OAI
