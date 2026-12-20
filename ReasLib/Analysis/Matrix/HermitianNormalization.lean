/-
Integration reference: https://github.com/lsernau/grh-lean
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Matrix.Hermitian

/-! # Normalizing a positive vector in a Hermitian form -/

public section

open scoped ComplexOrder
open Matrix


/-- A Hermitian form with a positive direction on a subspace represents one there. -/
theorem Matrix.IsHermitian.exists_eq_one {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]
    {β : Matrix m m 𝕜} (h : β.IsHermitian) (S : Submodule 𝕜 (m → 𝕜))
    (n : ¬∀ v ∈ S, star v ⬝ᵥ β *ᵥ v ≤ 0) : ∃ v ∈ S, star v ⬝ᵥ β *ᵥ v = 1 := by
  obtain ⟨v, hv, hn⟩ := not_forall₂.1 n
  let t := RCLike.re (star v ⬝ᵥ β *ᵥ v)
  have he : star v ⬝ᵥ β *ᵥ v = (t : 𝕜) := by
    apply RCLike.ext
    · exact (RCLike.ofReal_re t).symm
    · rw [h.im_star_dotProduct_mulVec_self, RCLike.ofReal_im]
  rw [he, RCLike.ofReal_nonpos] at hn
  have ht := lt_of_not_ge hn
  refine ⟨_, S.smul_mem ((Real.sqrt t : 𝕜)⁻¹) hv, ?_⟩
  rw [star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, he]
  simp only [smul_eq_mul, star_inv₀, RCLike.star_def, RCLike.conj_ofReal]
  rw [← mul_assoc, ← mul_inv, ← sq, ← RCLike.ofReal_pow, Real.sq_sqrt ht.le,
    inv_mul_cancel₀ (RCLike.ofReal_ne_zero.mpr ht.ne')]

end
