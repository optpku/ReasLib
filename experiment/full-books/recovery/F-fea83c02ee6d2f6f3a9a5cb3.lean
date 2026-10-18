import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_23
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_fea83c02ee6d2f6f3a9a5cb3






-- Declarations for this item will be appended below by the statement pipeline.

open scoped BigOperators Matrix.Norms.Frobenius

noncomputable section

section

variable {m n : ℕ}

local notation "Mmn" => Matrix (Fin m) (Fin n) ℝ

open IsotropicTwoDimensionalTotalVariation

/-
Definition 12.23 is a `bridge/view`: Definition 12.21 already fixes the isotropic
two-dimensional denoising objective, and Definition 12.22 already decomposes the isotropic
regularizer `TV_I` into the three diagonal components `ψ[i]`.

Domain sampling in the surrounding Chapter 12 API identifies:
- `core/canonical`: `two_dimensional_total_variation_denoising_objective` from Definition 12.12;
- `source-facing`: `TV_I` and the diagonal component family `isotropic_diagonal_component`;
- `core/canonical`: `denoising_data_fidelity`, `composite_model_objective`, and
  `finite_sum_objective`;
- `bridge/view`: the three-block family obtained by scaling the diagonal components by `λ`.

Primitive data here are only the datum `d`, the positive parameter `λ`, and the diagonal
component family from Definition 12.22. The public API should therefore be only the bridge from
the existing isotropic denoising owner to the canonical Chapter 10/8 composite finite-sum owner
layer, rather than a parallel local wrapper.
-/


local instance recovered_0 : NormedAddCommGroup Mmn :=
  Matrix.frobeniusNormedAddCommGroup


example : @recovered_0 = @_root_.instDefinition1223NormedAddCommGroupMatrix := rfl
#print axioms recovered_0

local instance recovered_1 : NormedSpace ℝ Mmn :=
  Matrix.frobeniusNormedSpace


example : @recovered_1 = @_root_.instDefinition1223NormedSpaceMatrix := rfl
#print axioms recovered_1
local notation "ψ[" i "]" => isotropic_diagonal_component m n i
local notation "G[" lam "]" =>
  ((fun i x ↦ (((lam : ℝ) * ψ[i] x : ℝ) : EReal)) : Fin 3 → Mmn → EReal)

/-  Definition 12.23: the isotropic total-variation denoising problem can be rewritten as the
composite objective with quadratic data-fidelity term `x ↦ (1 / 2) ‖x - d‖_F^2` and finite-sum
penalty term `∑ i : Fin 3, λ * ψ[i] x`. -/

theorem recovered_2
    (d : Mmn) (lam : PosReal) :
    two_dimensional_total_variation_denoising_objective TV_I d lam =
      composite_model_objective
        (denoising_data_fidelity d)
        (finite_sum_objective G[lam]) := by
  first
  | exact _root_.IsotropicTwoDimensionalTotalVariation.denoising_fits_dual_block_model
  | exact _root_.IsotropicTwoDimensionalTotalVariation.denoising_fits_dual_block_model (d := d) (lam := lam)
  | solve | apply _root_.IsotropicTwoDimensionalTotalVariation.denoising_fits_dual_block_model <;> assumption

#print axioms recovered_2

theorem recovered_3
    (d x : Mmn) (lam : PosReal) :
    two_dimensional_total_variation_denoising_objective TV_I d lam x =
      ((‖x - d‖ ^ (2 : ℕ) / 2 : ℝ) : EReal) +
        ∑ i : Fin 3, ↑((lam : ℝ) * ψ[i] x) := by
  first
  | exact _root_.IsotropicTwoDimensionalTotalVariation.denoising_fits_dual_block_model_apply
  | exact _root_.IsotropicTwoDimensionalTotalVariation.denoising_fits_dual_block_model_apply (d := d) (x := x) (lam := lam)
  | solve | apply _root_.IsotropicTwoDimensionalTotalVariation.denoising_fits_dual_block_model_apply <;> assumption

#print axioms recovered_3
end


end


end Recovery_F_fea83c02ee6d2f6f3a9a5cb3
