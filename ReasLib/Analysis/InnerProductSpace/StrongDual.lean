module

public import ReasLib.Analysis.Normed.StrongDual
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.RCLike.Basic

@[expose] public section

universe u

open InnerProductSpace (toDualMap)

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The normalization of a nonzero vector is a primal counterpart of its inner-product
functional. -/
lemma normalized_toDualMap_mem_primalCounterparts
    {a : E} (ha : a ≠ 0) :
    (‖a‖⁻¹ • a) ∈ primalCounterparts (toDualMap ℝ E a) := by
  have hnorma : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  have hnorm_normalized : ‖‖a‖⁻¹ • a‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) ha
  have htoDual_norm : ‖toDualMap ℝ E a‖ = ‖a‖ := (toDualMap ℝ E).norm_map a
  -- Unfold the owner and verify the unit-ball and norm-attainment clauses separately.
  unfold primalCounterparts
  constructor
  · exact hnorm_normalized.le
  · calc
      (toDualMap ℝ E a) (‖a‖⁻¹ • a) = inner ℝ a (‖a‖⁻¹ • a) := by
        rw [InnerProductSpace.toDualMap_apply_apply]
      _ = ‖a‖⁻¹ * inner ℝ a a := by
        rw [real_inner_smul_right]
      _ = ‖a‖⁻¹ * ‖a‖ ^ 2 := by
        rw [real_inner_self_eq_norm_sq]
      _ = ‖a‖ := by
        rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hnorma, one_mul]
      _ = ‖toDualMap ℝ E a‖ := by
        rw [htoDual_norm]

/-- Every primal counterpart of a nonzero vector’s inner-product functional has inner product
one with the normalized vector. -/
lemma normalized_inner_eq_one_of_mem_primalCounterparts
    {a x : E} (ha : a ≠ 0) (hx : x ∈ primalCounterparts (toDualMap ℝ E a)) :
    inner ℝ (‖a‖⁻¹ • a) x = 1 := by
  have hnorma : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  have happly : (toDualMap ℝ E a) x = ‖toDualMap ℝ E a‖ :=
    apply_eq_norm_of_mem_primalCounterparts hx
  have htoDual_norm : ‖toDualMap ℝ E a‖ = ‖a‖ := (toDualMap ℝ E).norm_map a
  have hinner_ax : inner ℝ a x = ‖a‖ := by
    -- Rewrite the owner equality into the ambient inner-product form.
    calc
      inner ℝ a x = (toDualMap ℝ E a) x := by
        rw [InnerProductSpace.toDualMap_apply_apply]
      _ = ‖toDualMap ℝ E a‖ := happly
      _ = ‖a‖ := htoDual_norm
  -- Normalize the attained pairing by scaling the first inner-product argument.
  calc
    inner ℝ (‖a‖⁻¹ • a) x = ‖a‖⁻¹ * inner ℝ a x := by
      rw [real_inner_smul_left]
    _ = ‖a‖⁻¹ * ‖a‖ := by
      rw [hinner_ax]
    _ = 1 := by
      rw [inv_mul_cancel₀ hnorma]

/-- Every primal counterpart of a nonzero vector’s inner-product functional equals the
normalized vector. -/
lemma eq_normalized_of_mem_primalCounterparts_toDualMap
    {a x : E} (ha : a ≠ 0) (hx : x ∈ primalCounterparts (toDualMap ℝ E a)) :
    x = ‖a‖⁻¹ • a := by
  have hnorm_normalized : ‖‖a‖⁻¹ • a‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) ha
  have hnorm_x : ‖x‖ = 1 := by
    have htoDual_ne : toDualMap ℝ E a ≠ 0 := by
      intro hzero
      apply ha
      exact (toDualMap ℝ E).injective (by simpa using hzero)
    exact norm_eq_one_of_mem_primalCounterparts htoDual_ne hx
  have hinner : inner ℝ (‖a‖⁻¹ • a) x = 1 :=
    normalized_inner_eq_one_of_mem_primalCounterparts ha hx
  -- Apply the equality case of Cauchy-Schwarz to the two unit vectors.
  have h_eq : ‖a‖⁻¹ • a = x :=
    (inner_eq_one_iff_of_norm_eq_one hnorm_normalized hnorm_x).mp hinner
  exact h_eq.symm

/-- The primal counterparts of a nonzero vector’s inner-product functional form the singleton
containing the normalized vector. -/
theorem primalCounterparts_toDualMap_eq_singleton_normalized
    {a : E} (ha : a ≠ 0) :
    primalCounterparts (toDualMap ℝ E a) = ({‖a‖⁻¹ • a} : Set E) := by
  ext x
  constructor
  · intro hx
    -- Every member equals the normalized vector.
    have hx_eq : x = ‖a‖⁻¹ • a :=
      eq_normalized_of_mem_primalCounterparts_toDualMap ha hx
    simpa [Set.mem_singleton_iff] using hx_eq
  · intro hx
    -- The normalized vector satisfies the defining primal-counterpart equalities.
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    exact normalized_toDualMap_mem_primalCounterparts ha

end
