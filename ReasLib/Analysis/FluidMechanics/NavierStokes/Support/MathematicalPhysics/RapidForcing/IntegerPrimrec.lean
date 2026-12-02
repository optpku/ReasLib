/- Adapted from openai/math, lean/OAI/MathematicalPhysics/RapidForcing/IntegerPrimrec.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
import ReasLib.Analysis.FluidMechanics.NavierStokes.Support.MathematicalPhysics.RapidForcing.Model
import ReasLib.Computability.Primrec.IntArithmetic

namespace OAI

section

open Encodable Denumerable
namespace RapidForcing
namespace EffectiveArithmetic

lemma encode_int_ofNat (n : ℕ) : Encodable.encode (Int.ofNat n) = 2 * n := by
  simp [encode, Equiv.intEquivNat, Equiv.intEquivNatSumNat,
    Equiv.natSumNatEquivNat]
  change Nat.bit false n = _
  simp [Nat.bit_val]

lemma encode_int_negSucc (n : ℕ) : Encodable.encode (Int.negSucc n) = 2 * n + 1 := by
  simp [encode, Equiv.intEquivNat, Equiv.intEquivNatSumNat,
    Equiv.natSumNatEquivNat]

lemma ofNat_int (n : ℕ) : Denumerable.ofNat ℤ n =
    if n % 2 = 0 then Int.ofNat (n / 2) else Int.negSucc (n / 2) := by
  apply Encodable.encode_injective
  rw [encode_ofNat]
  split_ifs with hn
  · rw [encode_int_ofNat]
    omega
  · rw [encode_int_negSucc]
    omega

lemma primrec_int_ofNat : Primrec Int.ofNat :=
  Primrec.int_natCast

lemma primrec_int_negSucc : Primrec Int.negSucc :=
  Primrec.int_negSucc

lemma primrec_int_cases {A B : Type} [Primcodable A] [Primcodable B]
    {f : A → ℤ} (hf : Primrec f) {p q : A → ℕ → B}
    (hp : Primrec₂ p) (hq : Primrec₂ q) :
    Primrec (fun a => Int.rec (motive := fun _ => B) (p a) (q a) (f a)) :=
  Primrec.int_casesOn hf hp hq

lemma primrec_int_natAbs : Primrec Int.natAbs :=
  Primrec.int_natAbs

lemma primrec_int_toNat : Primrec Int.toNat :=
  Primrec.int_toNat

lemma primrec_int_neg : Primrec (fun z : ℤ => -z) :=
  Primrec.int_neg

end EffectiveArithmetic
end RapidForcing

end

end OAI
