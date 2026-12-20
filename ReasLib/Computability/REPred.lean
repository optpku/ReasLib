/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Computability.Reduce
public import Mathlib.Computability.RE
import Mathlib.Computability.Primrec.List

/-!
# Closure of recursively enumerable predicates

Recursive enumerability is preserved by pullback along a many-one reduction and, in
particular, by reading a predicate on natural numbers on the sole coordinate of a
one-element tuple. The existential projection of a computable predicate on a product of
primcodable types is recursively enumerable by searching the natural-number codes of
possible witnesses.
-/

@[expose] public section

namespace Hilbert10

/-- Pulling back a recursively enumerable predicate on `ℕ` along the computable projection
from one-element tuples to their sole coordinate preserves recursive enumerability. -/
theorem REPred.fin_one {R : ℕ → Prop} (hR : REPred R) : REPred fun v : Fin 1 → ℕ => R (v 0) :=
  Partrec.comp hR ((Primrec.fin_app.comp Primrec.id (Primrec.const 0)).to_comp)

/-- Recursive enumerability transfers backwards along a many-one reduction. -/
theorem REPred.of_manyOneReducible {α β : Type*} [Primcodable α] [Primcodable β] {p : α → Prop}
    {q : β → Prop} (h : p ≤₀ q) (hq : REPred q) : REPred p := by
  obtain ⟨f, hf, hfp⟩ := h
  refine (Partrec.comp hq hf).of_eq fun a => ?_
  rw [propext (hfp a)]

end Hilbert10

/-- The existential projection of a computable predicate on a product of two
`Primcodable` types is recursively enumerable.

The search uses `Nat.rfindOpt` over natural-number codes of witnesses. At stage `n`,
it returns a decoded witness if it satisfies `P`, and `none` if decoding fails or the
predicate is false. Every witness is reached at its encoding by `Encodable.encodek`. -/
theorem ComputablePred.rePred_exists {α β : Type*} [Primcodable α] [Primcodable β]
    {P : α × β → Prop} (hP : ComputablePred P) : REPred fun a => ∃ b, P (a, b) := by
  obtain ⟨_inst, hPc⟩ := hP
  classical
  have hg : Computable₂ fun (a : α) (n : ℕ) =>
      (Encodable.decode (α := β) n).bind fun b => if P (a, b) then some b else none := by
    refine Computable.option_bind (Computable.decode.comp Computable.snd) ?_
    have hdec : Computable fun z : (α × ℕ) × β => decide (P (z.1.1, z.2)) :=
      hPc.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)
    exact (Computable.cond hdec (Computable.option_some.comp Computable.snd)
      (Computable.const none)).of_eq fun z => by by_cases h : P (z.1.1, z.2) <;> simp [h]
  refine ((Partrec.rfindOpt hg).dom_re).of_eq fun a => ?_
  simp only [Nat.rfindOpt_dom]
  constructor
  · rintro ⟨n, b, hb⟩
    cases hd : Encodable.decode (α := β) n with
    | none =>
      rw [hd] at hb
      simp at hb
    | some c =>
      rw [hd] at hb
      by_cases hP : P (a, c)
      · exact ⟨c, hP⟩
      · simp only [Option.bind, ite_eq_right hP] at hb
        simp at hb
  · rintro ⟨b, hb⟩
    exact ⟨Encodable.encode b, b, by simp [Encodable.encodek, hb]⟩
