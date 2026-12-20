/-
Integration reference: https://github.com/lsernau/grh-lean
Project repository: https://github.com/optpku/ReasLib
-/

import Mathlib.RingTheory.Length

/-! Relative length of a pair of submodules over an arbitrary ring. -/

set_option autoImplicit false

namespace Submodule
open Module LinearMap

variable {A M M' m : Type*} [Ring A] [AddCommGroup M] [Module A M]
  [AddCommGroup M'] [Module A M'] [Fintype m] (S T : Submodule A M)
  {S' T' : Submodule A M'} (f : M →ₗ[A] M')

/-- The length of S/(S ∩ T) as an A-module, for submodules S, T of M. -/
noncomputable def relLength := length A (S ⧸ T.submoduleOf S)

lemma relLength_ker : relLength S f.ker = length A (S.map f) :=
  f.range_domRestrict S ▸ (f.domRestrict S).quotKerEquivRange.length_eq

lemma relLength_eq_length_map_mkQ : relLength S T =
  length A (S.map T.mkQ) := by simp [← relLength_ker]

lemma relLength_comap : relLength S (comap f T') = relLength (S.map f) T' := by
  rw [relLength_eq_length_map_mkQ _ T', ← map_comp, ← relLength_ker, f.ker_comp, ker_mkQ]

lemma relLength_iInf_le (T : m → _) : relLength S (⨅ i, T i) ≤ ∑ i, relLength S (T i) :=
  (length_le_of_injective _ (ker_eq_bot.1 (ker_liftQ_eq_bot' _ (LinearMap.pi fun _ ↦ mkQ _) (by
    simp! [ker_pi, submoduleOf])))).trans_eq (length_pi_of_fintype ..)

lemma relLength_add_length_inf : relLength S T + length A ↥(S ⊓ T) = length A S := by
  erw [add_comm, ← length_eq_add_of_exact _ _ (inclusion_injective inf_le_left) (mkQ_surjective _)]
  simp! [exact_iff, range_inclusion, submoduleOf]

@[simp] lemma relLength_bot : relLength S ⊥ = length A S := by rw [← ker_id, relLength_ker,
  S.map_id]

variable {S T}

/-- The quotient of S by its intersection with the preimage of T' embeds in S' modulo T'
intersected with S'. It surjects onto S modulo its intersection with T. -/
lemma relLength_le_of_preimage_le (h : ∀ x ∈ S, f x ∈ S') (h' : ∀ x ∈ S, f x ∈ T' → x ∈ T) : relLength S T ≤
    relLength S' T' := (length_le_of_surjective _ (factor_surjective (h' _ ·.2))).trans
    (length_le_of_injective (mapQ _ _ (f.restrict h) le_rfl) (by simp [← ker_eq_bot, ker_mapQ]))

lemma relLength_mono {S' T'} : S ≤ S' → T' ≤ T → relLength S T ≤ relLength S' T' :=
  (relLength_le_of_preimage_le id · ∘ by tauto)

@[simp] lemma relLength_eq_zero : relLength S T = 0 ↔ S ≤ T := by simp [relLength, length_quotient]

lemma length_mono : S ≤ T → length A S ≤ length A T := (by simpa using relLength_mono · (le_refl ⊥))

lemma length_le_of_le_map S (h : T' ≤ .map f S) : length A T' ≤ length A S := by
  grw [length_mono h, ← relLength_ker, ← relLength_add_length_inf S f.ker]; simp


/-- Relative length satisfies a triangle inequality, even for modules of infinite length. -/
lemma relLength_triangle (L K N : Submodule A M) :
    relLength L N ≤ relLength L K + relLength K N := by
  rw [relLength_eq_length_map_mkQ L N, ← relLength_add_length_inf _ (K.map N.mkQ)]
  exact add_le_add
    (by rw [← relLength_comap]; exact relLength_mono le_rfl (le_comap_map _ _))
    ((length_mono inf_le_right).trans_eq (relLength_eq_length_map_mkQ K N).symm)

/-- Combine finite bounds on two successive relative lengths. -/
lemma relLength_trans {L K N : Submodule A M} {m n : ℕ}
    (h : relLength L K ≤ m) (g : relLength K N ≤ n) :
    relLength L N ≤ ↑(m + n) := by
  rw [Nat.cast_add]
  exact (relLength_triangle L K N).trans (add_le_add h g)

end Submodule
