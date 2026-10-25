import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Module.FiniteDimension
noncomputable section
open Set InnerProductSpace LinearMap ContinuousLinearMap Function
open scoped InnerProduct
namespace OptlibRecovery.InvBounded
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

lemma KerA_bot (A : X →L[ℝ] Y) (fullrank : Injective A) : ker A.toLinearMap = ⊥ :=
  LinearMap.ker_eq_bot.mpr fullrank

lemma KerA_eq_KerA'A (A : X →L[ℝ] Y) [CompleteSpace X] [CompleteSpace Y] :
    ker A.toLinearMap = ker (A†.comp A).toLinearMap := A.ker_adjoint_comp_self.symm

lemma KerA'A_bot (A : X →L[ℝ] Y) [CompleteSpace X] [CompleteSpace Y] (fullrank : Injective A) :
    ker (A†.comp A).toLinearMap = ⊥ :=
  LinearMap.ker_eq_bot.mpr (A.adjoint_comp_self_injective_iff.mpr fullrank)

lemma A'A_inj (A : X →L[ℝ] Y) [CompleteSpace X] [CompleteSpace Y] (fullrank : Injective A) :
    Injective (A†.comp A) := A.adjoint_comp_self_injective_iff.mpr fullrank

lemma A'A_Sur (A : X →L[ℝ] Y) [CompleteSpace X] [CompleteSpace Y]
    [FiniteDimensional ℝ X] (fullrank : Injective A) : Surjective (A†.comp A) :=
  LinearMap.surjective_of_injective (f:=(A†.comp A).toLinearMap) (A.adjoint_comp_self_injective_iff.mpr fullrank)

lemma inv_bounded₁ (A : X →L[ℝ] Y) [CompleteSpace X] [CompleteSpace Y]
    [FiniteDimensional ℝ X] (fullrank : Injective A) :
    ∃ C > 0, ∀ x : X, ‖x‖ ≤ C*‖(A†.comp A) x‖ := by
  obtain ⟨K, hK, hAnti⟩ := (A†.comp A).toLinearMap.injective_iff_antilipschitz.mp
    (A.adjoint_comp_self_injective_iff.mpr fullrank)
  exact ⟨(K : ℝ), by exact_mod_cast hK, fun x => (A†.comp A).bound_of_antilipschitz hAnti x⟩

lemma inv_bounded₂' (A : X →L[ℝ] Y) [CompleteSpace X] [CompleteSpace Y] :
    ∃ C > 0, ∀ x : X, ‖(A†.comp A) x‖ ≤ C*‖A x‖ := by
  obtain ⟨C, hC, h⟩ := (A†).bound
  exact ⟨C, hC, fun x => h (A x)⟩

lemma inv_bounded₂ (A : X →L[ℝ] Y) [CompleteSpace X] [CompleteSpace Y]
    [FiniteDimensional ℝ X] (fullrank : Injective A) :
    ∃ C > 0, ∀ x : X, ‖x‖ ≤ C*‖A x‖ := by
  obtain ⟨K, hK, hAnti⟩ := A.toLinearMap.injective_iff_antilipschitz.mp fullrank
  exact ⟨(K : ℝ), by exact_mod_cast hK, fun x => A.bound_of_antilipschitz hAnti x⟩
end OptlibRecovery.InvBounded
