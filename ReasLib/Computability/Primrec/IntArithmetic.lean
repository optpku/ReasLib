/-
Source: https://github.com/openai/math
-/

/-
Adapted from the OpenAI Navier–Stokes formalization, openai/math at
adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0).
-/
module

public import ReasLib.Computability.Primrec.Int

/-! # Primitive-recursive integer arithmetic and comparisons -/

@[expose] public section

namespace Primrec

theorem int_negSucc : Primrec Int.negSucc :=
  Primrec.encode_iff.mp nat_double_succ

/-- Primitive recursion over the two constructors of an integer. -/
theorem int_casesOn {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → ℤ} {g h : α → ℕ → β} (hf : Primrec f) (hg : Primrec₂ g) (hh : Primrec₂ h) :
    Primrec (fun a => Int.casesOn (motive := fun _ => β) (f a) (g a) (h a)) :=
  (sumCasesOn (intEquivNatSumNat.comp hf) hg hh).of_eq
    (fun a => by cases f a <;> rfl)

theorem int_add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  have h := int_subNat.comp
    (nat_add.comp (int_toNat.comp fst) (int_toNat.comp snd))
    (nat_add.comp (int_natNegPart.comp fst) (int_natNegPart.comp snd))
  exact h.of_eq (fun p => by dsimp [Int.natNegPart]; omega)

theorem int_sub : Primrec₂ ((· - ·) : ℤ → ℤ → ℤ) :=
  (int_add.comp fst (int_neg.comp snd)).of_eq (fun _ => (sub_eq_add_neg _ _).symm)

theorem int_le : PrimrecRel ((· ≤ ·) : ℤ → ℤ → Prop) :=
  (int_nonneg.comp (int_sub.comp snd fst)).of_eq (fun p => by simp)

theorem int_lt : PrimrecRel ((· < ·) : ℤ → ℤ → Prop) :=
  ((int_le.comp snd fst).not).of_eq (fun _ => not_le)

/-- Euclidean division of an integer by a natural number, including divisor zero. -/
theorem int_ediv_nat : Primrec₂ (fun (z : ℤ) (n : ℕ) => z / (n : ℤ)) := by
  let f : ℤ × ℕ → ℤ := fun p => Int.casesOn p.1
    (fun m => Int.ofNat (m / p.2))
    (fun m => Nat.casesOn p.2 0 (fun n => Int.negSucc (m / (n + 1))))
  have h : Primrec f := by
    apply int_casesOn fst
    · exact int_natCast.comp (nat_div.comp snd (snd.comp fst))
    · exact nat_casesOn (snd.comp fst) (const 0)
        (int_negSucc.comp (nat_div.comp (snd.comp fst) (succ.comp snd))).to₂
  exact h.of_eq (fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl)

/-- Euclidean division on integers is primitive recursive for either sign of the divisor. -/
theorem int_ediv : Primrec₂ ((· / ·) : ℤ → ℤ → ℤ) := by
  have h := int_casesOn (f := fun p : ℤ × ℤ => p.2)
    (g := fun p n => p.1 / (n : ℤ)) (h := fun p n => -(p.1 / ((n + 1 : ℕ) : ℤ)))
    snd (int_ediv_nat.comp (fst.comp fst) snd)
    (int_neg.comp (int_ediv_nat.comp (fst.comp fst) (succ.comp snd)))
  refine h.of_eq fun ⟨a, b⟩ => ?_
  cases b with
  | ofNat n => rfl
  | negSucc n => exact (Int.ediv_neg a (n + 1)).symm

theorem int_emod : Primrec₂ ((· % ·) : ℤ → ℤ → ℤ) :=
  (int_sub.comp fst (int_mul.comp snd int_ediv)).of_eq (fun p => (Int.emod_def p.1 p.2).symm)

end Primrec
