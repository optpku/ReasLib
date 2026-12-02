/- Adapted from openai/math, lean/OAI/Analysis/PeriodicLattice/Arithmetic.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
import ReasLib.Analysis.FluidMechanics.NavierStokes.Support.Analysis.PeriodicLattice.ProfileJets
import ReasLib.Computability.PrimrecNat
import ReasLib.Computability.Primrec.IntArithmetic

namespace OAI

/-! Recursive arithmetic and effective profile syntax. -/

namespace PeriodicLattice

local instance finiteFunctionEncodingArithmetic {n : ℕ} {A : Type*} [Encodable A] :
    Encodable (Fin n → A) := Encodable.finArrow

noncomputable section

namespace RecursiveArithmetic
open Encodable Primrec

theorem natPow : Primrec₂ (fun a b : ℕ => a ^ b) :=
  Primrec.nat_pow

theorem factorial : Primrec Nat.factorial :=
  Primrec.nat_factorial

@[simp] theorem encode_int_ofNat (n : ℕ) : encode (n : ℤ) = 2 * n := rfl
@[simp] theorem encode_int_negSucc (n : ℕ) : encode (Int.negSucc n) = 2 * n + 1 := rfl

theorem intOfNat : Primrec (fun n : ℕ => (n : ℤ)) :=
  Primrec.int_natCast

theorem intNegSucc : Primrec Int.negSucc :=
  Primrec.int_negSucc

theorem intNatAbs : Primrec Int.natAbs :=
  Primrec.int_natAbs

theorem intNegative : PrimrecPred (fun z : ℤ => z < 0) :=
  (Primrec.int_lt.comp Primrec.id (Primrec.const 0))

theorem intAbsSign {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → ℤ} {g h : α → ℕ → β} (hf : Primrec f) (hg : Primrec₂ g) (hh : Primrec₂ h) :
    Primrec (fun a => if f a < 0 then h a (f a).natAbs else g a (f a).natAbs) :=
  Primrec.ite (intNegative.comp hf) (hh.comp Primrec.id (intNatAbs.comp hf))
    (hg.comp Primrec.id (intNatAbs.comp hf))

theorem intNeg : Primrec (fun z : ℤ => -z) :=
  Primrec.int_neg

theorem intSubNat : Primrec₂ (fun a b : ℕ => (a : ℤ) - b) :=
  Primrec.int_subNat

theorem intAdd : Primrec₂ (fun a b : ℤ => a + b) :=
  Primrec.int_add

theorem intSub : Primrec₂ (fun a b : ℤ => a - b) :=
  Primrec.int_sub

theorem intMul : Primrec₂ (fun a b : ℤ => a * b) :=
  Primrec.int_mul

theorem intLE : PrimrecRel (fun a b : ℤ => a ≤ b) :=
  Primrec.int_le

end RecursiveArithmetic

attribute [fun_prop] Primrec
attribute [fun_prop] Primrec.id Primrec.const Primrec.comp Primrec.pair Primrec.fst Primrec.snd
attribute [fun_prop] RecursiveArithmetic.intOfNat RecursiveArithmetic.intNatAbs
attribute [fun_prop] RecursiveArithmetic.intNeg RecursiveArithmetic.factorial
namespace RecursiveArithmetic
@[fun_prop] theorem int_add : Primrec (fun p : ℤ × ℤ => p.1 + p.2) := intAdd
@[fun_prop] theorem int_sub : Primrec (fun p : ℤ × ℤ => p.1 - p.2) := intSub
@[fun_prop] theorem int_mul : Primrec (fun p : ℤ × ℤ => p.1 * p.2) := intMul
@[fun_prop] theorem nat_add : Primrec (fun p : ℕ × ℕ => p.1 + p.2) := Primrec.nat_add
@[fun_prop] theorem nat_sub : Primrec (fun p : ℕ × ℕ => p.1 - p.2) := Primrec.nat_sub
@[fun_prop] theorem nat_mul : Primrec (fun p : ℕ × ℕ => p.1 * p.2) := Primrec.nat_mul
@[fun_prop] theorem nat_pow : Primrec (fun p : ℕ × ℕ => p.1 ^ p.2) := natPow
@[fun_prop] theorem nat_div : Primrec (fun p : ℕ × ℕ => p.1 / p.2) := Primrec.nat_div
@[fun_prop] theorem nat_mod : Primrec (fun p : ℕ × ℕ => p.1 % p.2) := Primrec.nat_mod
@[fun_prop] theorem nat_max : Primrec (fun p : ℕ × ℕ => max p.1 p.2) := Primrec.nat_max
@[fun_prop] theorem natSucc : Primrec Nat.succ := Primrec.succ

@[fun_prop] theorem list_cons {α : Type*} [Primcodable α] :
    Primrec (fun p : α × List α => p.1 :: p.2) := Primrec.list_cons

@[fun_prop] theorem list_append {α : Type*} [Primcodable α] :
    Primrec (fun p : List α × List α => p.1 ++ p.2) := Primrec.list_append

@[fun_prop] theorem natListSum : Primrec (List.sum : List ℕ → ℕ) :=
  (Primrec.list_foldr Primrec.id (Primrec.const 0) (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    (fun l => by dsimp only; induction l <;> simp_all)

@[fun_prop] theorem natListProd : Primrec (List.prod : List ℕ → ℕ) :=
  (Primrec.list_foldr Primrec.id (Primrec.const 1) (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    (fun l => by dsimp only; induction l <;> simp_all)

end RecursiveArithmetic

namespace RecursiveArithmetic
@[fun_prop] theorem bool_cond {α β : Type*} [Primcodable α] [Primcodable β]
    {p : α → Bool} {f g : α → β} (hp : Primrec p) (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => if p a then f a else g a) :=
  (Primrec.cond hp hf hg).of_eq (fun a => by cases p a <;> rfl)

@[fun_prop] theorem listMap {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : α → List β} {g : α × β → γ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => (f a).map (fun b => g (a,b))) := Primrec.list_map hf hg

@[fun_prop] theorem listFlatMap {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : α → List β} {g : α × β → List γ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => (f a).flatMap (fun b => g (a,b))) := Primrec.list_flatMap hf hg
end RecursiveArithmetic

namespace ProfileJets
open RecursiveArithmetic

@[fun_prop] theorem factorBound_primrec : Primrec factorBound := by
  unfold factorBound; fun_prop
@[fun_prop] theorem productBound_primrec : Primrec productBound := by
  exact natListProd.comp (Primrec.list_map Primrec.id (factorBound_primrec.comp Primrec.snd).to₂)
@[fun_prop] theorem termBound_primrec : Primrec termBound := by
  unfold termBound; fun_prop
@[fun_prop] theorem bound_primrec : Primrec bound := by
  exact natListSum.comp (Primrec.list_map Primrec.id (termBound_primrec.comp Primrec.snd).to₂)

@[fun_prop] theorem multPrefix_primrec :
    Primrec (fun p : ℤ × List Factor × Expr => multPrefix p.1 p.2.1 p.2.2) := by
  have hh : Primrec (fun p : (ℤ × List Factor × Expr) × Term =>
      (p.1.1 * p.2.1, p.1.2.1 ++ p.2.2)) := by fun_prop
  exact Primrec.list_map (Primrec.snd.comp Primrec.snd) hh.to₂

@[fun_prop] theorem diffFactor_primrec : Primrec diffFactor := by
  unfold diffFactor; fun_prop

@[fun_prop] theorem diffProduct_primrec : Primrec diffProduct := by
  have hh : Primrec (fun p : List Factor × Factor × List Factor × Expr =>
      multPrefix 1 p.2.2.1 (diffFactor p.2.1) ++ multPrefix 1 [p.2.1] p.2.2.2) := by
    fun_prop
  exact (Primrec.list_rec Primrec.id (Primrec.const []) hh.to₂).of_eq
    (fun l => by dsimp only; induction l <;> simp_all [diffProduct])

@[fun_prop] theorem diffTerm_primrec : Primrec diffTerm := by
  unfold diffTerm; fun_prop
@[fun_prop] theorem diff_primrec : Primrec diff := by
  exact Primrec.list_flatMap Primrec.id (diffTerm_primrec.comp Primrec.snd).to₂
@[fun_prop] theorem jet_primrec : Primrec (fun p : Expr × ℕ => jet p.1 p.2) := by
  exact Primrec.nat_iterate Primrec.snd Primrec.fst (diff_primrec.comp Primrec.snd)

@[fun_prop] theorem pulseBound_primrec : Primrec pulseBound := by
  unfold pulseBound; fun_prop
@[fun_prop] theorem bumpBound_primrec : Primrec bumpBound := by
  unfold bumpBound; fun_prop
end ProfileJets

namespace RecursiveArithmetic
@[fun_prop] theorem inputMachine : Primrec Input.machine :=
  Primrec.fst.comp (Primrec.of_equiv (e := Input.codeEquiv))
@[fun_prop] theorem inputWord : Primrec Input.word :=
  Primrec.snd.comp (Primrec.of_equiv (e := Input.codeEquiv))
@[fun_prop] theorem machineStates : Primrec Machine.states :=
  Primrec.fst.comp (Primrec.of_equiv (e := Machine.codeEquiv))
@[fun_prop] theorem machineSymbols : Primrec Machine.symbols :=
  (Primrec.fst.comp Primrec.snd).comp (Primrec.of_equiv (e := Machine.codeEquiv))
@[fun_prop] theorem machineStart : Primrec Machine.start :=
  (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).comp (Primrec.of_equiv (e := Machine.codeEquiv))
@[fun_prop] theorem listLength {α : Type*} [Primcodable α] : Primrec (List.length : List α → ℕ) :=
  Primrec.list_length

@[fun_prop] theorem ofDigits : Primrec (fun p : ℕ × List ℕ => Nat.ofDigits p.1 p.2) := by
  have hg : Primrec (fun p : (ℕ × List ℕ) × ℕ × ℕ => p.2.1 + p.1.1 * p.2.2) := by fun_prop
  exact (Primrec.list_foldr Primrec.snd (Primrec.const 0) hg.to₂).of_eq
    (fun p => by dsimp only; induction p.2 <;> simp_all [Nat.ofDigits])

@[fun_prop] theorem sumRange {α : Type*} [Primcodable α] {f : α → ℕ} {g : α → ℕ → ℕ}
    (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec (fun a => ∑ i ∈ Finset.range (f a), g a i) := by
  have hh := natListSum.comp (Primrec.list_map (Primrec.list_range.comp hf) hg)
  exact hh.of_eq (fun a => by simpa only [List.toFinset_range] using (List.sum_toFinset (g a) List.nodup_range).symm)
end RecursiveArithmetic

namespace CompilerPlanar
@[fun_prop] theorem radix_primrec : Primrec radix := by unfold radix; fun_prop
@[fun_prop] theorem loadingCode_primrec : Primrec loadingCode := by
  have he : loadingCode = fun d => Nat.ofDigits (radix d) d.word * radix d ^ (d.word.length+1) +
      d.machine.start * radix d ^ (2*(d.word.length+1)) := by
    funext d
    simp [loadingCode, StackCode.configurationCode, StackCode.stackExecution,
      StackCode.initialCode, StackCode.pack, Scales.width]
    rw [pow_mul]; ring
  rw [he]; fun_prop
end CompilerPlanar

namespace Scales
open RecursiveArithmetic
@[fun_prop] theorem capacity_primrec : Primrec (fun p : ℕ × ℕ × ℕ => capacity p.1 p.2.1 p.2.2) := by
  unfold capacity codeExponent width; fun_prop
@[fun_prop] theorem exponent_primrec : Primrec (fun p : ℕ × ℕ => exponent p.1 p.2) := by
  unfold exponent codeExponent width; fun_prop
@[fun_prop] theorem crudeSlotBound_primrec :
    Primrec (fun p : ℕ × ℕ × ℕ × ℕ => crudeSlotBound p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold crudeSlotBound; fun_prop
@[fun_prop] theorem allSlotsBound_primrec :
    Primrec (fun p : ℕ × ℕ × ℕ × ℕ => allSlotsBound p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have h : Primrec (fun p : ℕ × ℕ × ℕ × ℕ =>
      ∑ n ∈ Finset.range (max 1 p.2.2.1), (n+3)^p.2.2.2 * crudeSlotBound p.1 p.2.1 p.2.2.1 n) := by
    have hg : Primrec (fun p : (ℕ × ℕ × ℕ × ℕ) × ℕ =>
        (p.2+3)^p.1.2.2.2 * crudeSlotBound p.1.1 p.1.2.1 p.1.2.2.1 p.2) := by fun_prop
    exact sumRange (by fun_prop) hg.to₂
  unfold allSlotsBound weightBound
  exact Primrec.nat_add.comp (by fun_prop) h
end Scales
namespace Planar
@[fun_prop] theorem planarBound_primrec : Primrec (fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
    planarBound p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2) := by
  unfold planarBound; fun_prop
end Planar

end
end PeriodicLattice

end OAI
