/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Meromorphic.Order

/-!
# Testing for a simple pole by a limit

Multiplying a meromorphic germ by the local coordinate shifts its order by
one. A zero limit of this product detects cancellations including removable
singularities with a noncanonical value at the centre.
-/

public section

open Filter Topology

namespace MeromorphicAt

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {f : 𝕜 → 𝕜} {p c : 𝕜} (hf : MeromorphicAt f p)
include hf

theorem order_nonneg_iff_tendsto_sub_mul_zero :
    0 ≤ meromorphicOrderAt f p ↔ Tendsto (fun z ↦ (z - p) * f z) (𝓝[≠] p) (𝓝 0) := by
  have hg : MeromorphicAt (· - p) p := by fun_prop
  erw [tendsto_zero_iff_meromorphicOrderAt_pos (hg.mul hf), meromorphicOrderAt_mul hg hf,
    meromorphicOrderAt_id_sub_const]
  cases meromorphicOrderAt f p with
  | top => simp
  | coe n =>
    simp only [← WithTop.coe_one, ← WithTop.coe_zero, ← WithTop.coe_add, WithTop.coe_lt_coe,
      WithTop.coe_le_coe]
    omega

theorem order_eq_neg_one_iff_tendsto_sub_mul :
    meromorphicOrderAt f p = -1 ↔
      ∃ a ≠ (0 : 𝕜), Tendsto (fun z ↦ (z - p) * f z) (𝓝[≠] p) (𝓝 a) := by
  have hg : MeromorphicAt (· - p) p := by fun_prop
  erw [tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero (hg.mul hf), meromorphicOrderAt_mul hg hf,
    meromorphicOrderAt_id_sub_const]
  change meromorphicOrderAt f p = ((-1 : ℤ) : WithTop ℤ) ↔ _
  cases meromorphicOrderAt f p with
  | top => simp; decide
  | coe n =>
    simp only [← WithTop.coe_one, ← WithTop.coe_zero, ← WithTop.coe_add,
      WithTop.coe_inj]
    omega

end MeromorphicAt
