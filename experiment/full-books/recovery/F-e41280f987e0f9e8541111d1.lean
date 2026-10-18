import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Corollary_6_29
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_e41280f987e0f9e8541111d1

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name





-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

open WithLp (ofLp toLp)
open scoped RealInnerProductSpace

section

variable {ι : Type*} [Fintype ι]

local notation "X" => ι → ℝ
local notation "E" => EuclideanSpace ℝ ι
local notation "Δ" => (toLp 2 '' (stdSimplex ℝ ι : Set X) : Set E)
local notation "K" => (toLp 2 '' (Set.Ici (0 : X) : Set X) : Set E)
local notation "e" => (toLp 2 (1 : X) : E)

/- Corollary 6.29 is `source-facing`, but the owner abstraction for the projection statement is the
intrinsic Euclidean product `E = EuclideanSpace ℝ ι`, not the function-space norm on `ι → ℝ`.
Domain sampling for this file uses:
1. mathlib's `stdSimplex ℝ ι` as the canonical simplex owner on coordinates;
2. the intrinsic hyperplane owner `hyperplane` from Definition 1.10;
3. Theorem 6.27's owner-level hyperplane-shift identity
   `projection_mapping_hyperplane_inter_eq_shifted_projection_mapping`;
4. Theorem 6.41's variational characterization of Euclidean projection sets.

Primitive data:
- the Euclidean point `x : E`,
- the scalar shift `μ`,
- the simplex boundary condition on `((x.ofLp - μ • 1)⁺)`.

The coordinate simplex and nonnegative orthant therefore appear only as `bridge/view` data through
`toLp 2`, while the public corollary lives on the Euclidean owner `Δ = toLp 2 '' stdSimplex ℝ ι`.
-/


private lemma recovered_0 (x : X) :
    toLp 2 x ∈ (hyperplane e 1 : Set E) ↔ ∑ i, x i = 1 := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Corollary_6_29.0.mem_hyperplane_ones_iff_sum_eq_one")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Corollary_6_29.0.mem_hyperplane_ones_iff_sum_eq_one") (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Corollary_6_29.0.mem_hyperplane_ones_iff_sum_eq_one") <;> assumption

#print axioms recovered_0

private lemma recovered_1 :
    Δ = (hyperplane e 1 : Set E) ∩ K := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Corollary_6_29.0.stdSimplex_image_eq_hyperplane_inter_nonnegativeOrthant")
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Corollary_6_29.0.stdSimplex_image_eq_hyperplane_inter_nonnegativeOrthant") <;> assumption

#print axioms recovered_1

private lemma recovered_2 : Convex ℝ K := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Corollary_6_29.0.convex_nonnegativeOrthantImage")
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Corollary_6_29.0.convex_nonnegativeOrthantImage") <;> assumption

#print axioms recovered_2

private lemma recovered_3
    (z v : X) (hv : v ∈ Set.Ici (0 : X)) :
    inner ℝ (toLp 2 (z - z⁺)) (toLp 2 (v - z⁺)) ≤ 0 := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Corollary_6_29.0.inner_le_zero_of_mem_nonnegativeOrthant")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Corollary_6_29.0.inner_le_zero_of_mem_nonnegativeOrthant") (z := z) (v := v) (hv := hv)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Corollary_6_29.0.inner_le_zero_of_mem_nonnegativeOrthant") <;> assumption

#print axioms recovered_3

private theorem recovered_4 (z : E) :
    P[K] z = {toLp 2 z.ofLp⁺} := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Corollary_6_29.0.projection_mapping_nonnegativeOrthantImage_eq_singleton_posPart")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Corollary_6_29.0.projection_mapping_nonnegativeOrthantImage_eq_singleton_posPart") (z := z)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Corollary_6_29.0.projection_mapping_nonnegativeOrthantImage_eq_singleton_posPart") <;> assumption

#print axioms recovered_4

theorem recovered_5
    (x : E) (μ : ℝ) (hμ : ∑ i, ((x.ofLp - μ • (1 : X))⁺) i = 1) :
    P[Δ] x = {toLp 2 ((x.ofLp - μ • (1 : X))⁺)} := by
  first
  | exact _root_.projection_mapping_stdSimplex_eq_singleton_posPart_sub_smul_one
  | exact _root_.projection_mapping_stdSimplex_eq_singleton_posPart_sub_smul_one (x := x) (μ := μ) (hμ := hμ)
  | solve | apply _root_.projection_mapping_stdSimplex_eq_singleton_posPart_sub_smul_one <;> assumption

#print axioms recovered_5
end


end


end Recovery_F_e41280f987e0f9e8541111d1
