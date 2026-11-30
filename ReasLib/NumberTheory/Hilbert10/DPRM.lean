/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

module

public import ReasLib.NumberTheory.Diophantine.PartialRecursive
import ReasLib.NumberTheory.Hilbert10.TupleCoding

public section

namespace Hilbert10

/-- **DPRM.** A recursively enumerable predicate on `Fin n`-tuples is Diophantine.

The tuple is coded into one number, the unary case is applied to the decoded predicate, and the
coding is imposed by its own Diophantine graph. -/
theorem REPred.dioph {n : ℕ} {R : (Fin n → ℕ) → Prop} (h : REPred R) :
    Dioph {x : Fin n → ℕ | R x} := by
  have hRE : REPred fun z : ℕ => R (tupleDecode n z) :=
    Partrec.comp h (computable_tupleDecode n)
  have h1 : Dioph {v : Fin 1 → ℕ | R (tupleDecode n (v 0))} := REPred.dioph_nat hRE
  have h2 : Dioph {u : (Fin n ⊕ Unit) → ℕ | R (tupleDecode n (u (.inr ())))} :=
    Dioph.reindex_dioph (Fin n ⊕ Unit) (fun _ : Fin 1 => (Sum.inr () : Fin n ⊕ Unit)) h1
  have h3 : Dioph {u : (Fin n ⊕ Unit) → ℕ |
      tupleCode (fun i => u (.inl i)) = u (.inr ())} := (expDioph_tupleCode_graph n).dioph
  refine ((h3.inter h2).ex_dioph).ext fun v => ?_
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨x, hcode, hR⟩
    rw [← hcode] at hR
    rwa [tupleDecode_tupleCode] at hR
  · intro hv
    exact ⟨fun _ => tupleCode v, rfl, by rwa [tupleDecode_tupleCode]⟩

end Hilbert10
