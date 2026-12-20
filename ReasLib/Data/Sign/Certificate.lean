/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Sign.Defs
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Pi

/-!
# Finite certificates for sign partitions

A finite family of sign tests partitions the domain into finitely many sign patterns.
If agreement on a finite certificate implies a relation within each pattern, one
certificate works on the entire domain. It consists of the original tests together
with the union of the certificates for all patterns.
-/

public section

namespace SignType

/-- A finite sign partition with a
certificate on every cell admits a single certificate across all cells. -/
lemma exists_signCertificate_of_strata {Ω Test : Type*} (observe : Ω → Test → SignType)
    (tests : Finset Test) (relation : Ω → Ω → Prop)
    (h : ∀ pattern : tests → SignType, ∃ certificate : Finset Test, ∀ {x y},
      (∀ c : tests, observe x c = pattern c) → (∀ c : tests, observe y c = pattern c) →
      (∀ c ∈ certificate, observe x c = observe y c) → relation x y) :
    ∃ certificate : Finset Test, ∀ {x y},
      (∀ c ∈ certificate, observe x c = observe y c) → relation x y := by
  classical
  -- There are finitely many sign patterns; keep the original tests and each local certificate.
  choose certificate hcertificate using h
  let combined := Finset.univ.biUnion certificate
  refine ⟨tests ∪ combined, fun {x y} hagree ↦ ?_⟩
  let pattern : tests → SignType := fun c ↦ observe x c
  refine hcertificate pattern (fun _ ↦ rfl)
    (fun c ↦ (hagree c (Finset.mem_union.mpr (.inl c.property))).symm) ?_
  intro c hc
  have hmem : c ∈ combined := Finset.mem_biUnion.mpr ⟨pattern, Finset.mem_univ _, hc⟩
  exact hagree c (Finset.mem_union.mpr (.inr hmem))

end SignType
