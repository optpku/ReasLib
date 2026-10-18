import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_4
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_38b57479b5a4dd5d53fad1eb



-- Declarations for this item will be appended below by the statement pipeline.

universe u

namespace Function

section

variable {E : Type u} [NormedAddCommGroup E]

/- Definition 7.4 is `source-facing`: the primitive data are a one-variable profile and the
factorization `f = g ∘ norm`. Domain sampling against the Chapter 2 properness owner
`IsProperExtendedRealFunction`, the Chapter 7 coordinate owner `Function.IsAbsolutelySymmetric`,
the Euclidean orthogonal-symmetry owner `IsSymmetricFunction`, and mathlib's real-normed-space
radius-realization owner `exists_norm_eq` shows the following split.

The owner split is therefore:
- `source-facing`: norm dependence via a one-variable proper profile,
- `core/canonical`: composition with `norm` on a normed additive ambient space,
- `bridge/view`: the Euclidean orthogonal-invariance characterization via `IsSymmetricFunction`.

Properness of the ambient function is derived from the profile together with realization of
nonnegative radii, so it should not remain parallel primitive data in the owner itself. -/

/-  Definition 7.4: an extended-real-valued function on a normed additive space is
norm-dependent when it factors through the ambient norm via a proper one-variable profile,
canonically extended by `⊤` on the negative ray. For `E = EuclideanSpace ℝ (Fin n)`, this is the
textbook notion on `ℝ^n`. -/

abbrev IsNormDependent := @_root_.Function.IsNormDependent

theorem recovered_1 (f : E → EReal) :
    IsNormDependent f ↔
      ∃ g : ℝ → EReal,
        IsProperExtendedRealFunction g ∧
          (∀ t : ℝ, t < 0 → g t = ⊤) ∧
            f = g ∘ norm := by
  first
  | exact _root_.Function.isNormDependent_iff_exists_profile
  | exact _root_.Function.isNormDependent_iff_exists_profile (f := f)
  | solve | apply _root_.Function.isNormDependent_iff_exists_profile <;> assumption

#print axioms Function.recovered_1

instance : IsNormDependent (fun _ : E ↦ (0 : EReal)) := by
  refine ⟨?_⟩
  -- Use the explicit scalar profile that is finite on the nonnegative ray and `⊤` on negatives.
  refine ⟨fun t ↦ if t < 0 then ⊤ else 0, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · -- The profile never takes the value `-∞`.
      intro t
      by_cases ht : t < 0
      · simp [ht]
      · simp [ht]
    · -- Radius `0` is in the effective domain.
      refine ⟨0, ?_⟩
      simp [effective_domain]
  · -- By construction the profile is `⊤` on the negative ray.
    intro t ht
    simp [ht]
  · -- On norms, the profile reduces to the constant value `0`.
    funext x
    simp [Function.comp_apply, norm_nonneg]

end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]

/-  A norm-dependent function is proper because its scalar profile is proper and agrees with the
function on the nonnegative norm ray. -/

theorem IsNormDependent.recovered_3 {f : E → EReal} (hf : IsNormDependent f) :
    IsProperExtendedRealFunction f := by
  first
  | exact _root_.Function.IsNormDependent.isProper
  | exact _root_.Function.IsNormDependent.isProper (f := f) (hf := hf)
  | solve | apply _root_.Function.IsNormDependent.isProper <;> assumption

#print axioms Function.IsNormDependent.recovered_3

instance (f : E → EReal) [hf : IsNormDependent f] : IsProperExtendedRealFunction f :=
  hf.isProper

end

section

open WithLp

variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable [Nonempty ι]

local notation "E" => EuclideanSpace ℝ ι

/-  Helper for Definition 7.4: an orthogonal matrix preserves the Euclidean norm of the associated
coordinate vector. -/

lemma recovered_5 (A : Matrix.orthogonalGroup ι ℝ) (x : ι → ℝ) :
    ‖toLp 2 (A • x)‖ = ‖toLp 2 x‖ := by
  first
  | exact _root_.Function.norm_toLp_orthogonalGroup_smul
  | exact _root_.Function.norm_toLp_orthogonalGroup_smul (A := A) (x := x)
  | solve | apply _root_.Function.norm_toLp_orthogonalGroup_smul <;> assumption

#print axioms Function.recovered_5

lemma recovered_6 (i0 : ι) (x : E) :
    ∃ A : Matrix.orthogonalGroup ι ℝ, toLp 2 (A • (Pi.single i0 ‖x‖ : ι → ℝ)) = x := by
  first
  | exact _root_.Function.exists_orthogonalGroup_smul_single_of_norm_eq
  | exact _root_.Function.exists_orthogonalGroup_smul_single_of_norm_eq (i0 := i0) (x := x)
  | solve | apply _root_.Function.exists_orthogonalGroup_smul_single_of_norm_eq <;> assumption

#print axioms Function.recovered_6

lemma recovered_7 {f : E → EReal} (i0 : ι)
    (hsym : IsSymmetricFunction Set.univ (f ∘ toLp 2)) {x y : E} (hxy : ‖x‖ = ‖y‖) :
    f x = f y := by
  first
  | exact _root_.Function.eq_of_same_norm_of_isSymmetricFunction
  | exact _root_.Function.eq_of_same_norm_of_isSymmetricFunction (f := f) (i0 := i0) (hsym := hsym) (x := x) (y := y) (hxy := hxy)
  | solve | apply _root_.Function.eq_of_same_norm_of_isSymmetricFunction <;> assumption

#print axioms Function.recovered_7

theorem recovered_8 (f : E → EReal) :
    IsNormDependent f ↔ IsSymmetricFunction Set.univ (f ∘ toLp 2) := by
  first
  | exact _root_.Function.isNormDependent_iff_isSymmetricFunction
  | exact _root_.Function.isNormDependent_iff_isSymmetricFunction (f := f)
  | solve | apply _root_.Function.isNormDependent_iff_isSymmetricFunction <;> assumption

#print axioms Function.recovered_8
end

end Function



end Recovery_F_38b57479b5a4dd5d53fad1eb
