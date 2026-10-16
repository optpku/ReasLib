import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_16
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_8b390a027cb08c20e2125674

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name





-- Declarations for this item will be appended below by the statement pipeline.

open scoped BigOperators InnerProduct

noncomputable section
open WithLp (toLp)

universe u

section

variable {ι : Type u} [Fintype ι]
variable {E : Type u}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "Eι" => PiLp (2 : ENNReal) (fun _ : ι ↦ E)

/- Example 6.16 is `source-facing`, expressed through the chapter's `core/canonical` owner
`prox[...]` on the canonical `PiLp (2 : ENNReal)` finite product. Domain sampling against
Definition 6.1, Theorem 6.6, Theorem 6.11, and Theorem 6.15 shows that the correct ambient
abstraction is an arbitrary finite index type `ι`: the mathematics uses only the finite family sum
and its cardinality, while the equal-coordinate `Fin m` presentation is merely a concrete view.
The primitive data are therefore `g`, its canonical properness witness
`IsProperExtendedRealFunction g`, `x`, and the finite index set; the coordinate-sum map and
constant-tuple correction are derived bridge data rather than a second public owner. The review
counterexample `g ≡ ⊤` shows that the nonempty-effective-domain half of properness is
semantically active here, so the source-facing example should reuse the project owner
`IsProperExtendedRealFunction` instead of a local no-`⊥` fragment. Theorem 6.15 is still the
right `bridge/view` owner for the Hilbert-space transport pattern, but its `CompleteSpace`-based
adjoint interface is stronger than the present source-facing example, so only the properness owner
is imported here rather than the full affine-map bridge. -/

-- Proof sketch: if `ι` is empty, then `PiLp (2 : ENNReal) (fun _ : ι ↦ E)` is a singleton, and
-- both sides reduce to that singleton. Otherwise write the proximal objective for
-- `y ↦ g (∑ i, y i)` on the canonical product model `PiLp (2 : ENNReal)`. The summation map has
-- adjoint the constant-tuple map `z ↦ (z, …, z)`, so the quadratic correction is a common
-- coordinate shift by `(1 / Fintype.card ι) • (z - ∑ i, x i)`. The hypothesis
-- `IsProperExtendedRealFunction g` supplies both the no-`⊥` condition and a finite-value witness,
-- preventing the degenerate `g ≡ ⊤` case in which the pulled-back proximal objective is constant
-- `⊤` on every affine fiber. This identifies the minimizing sets with the proximal set of
-- `(Fintype.card ι) g` at `∑ i, x i`.
/-  Helper for Example 6.16: constant tuples implement the adjoint of the coordinate-sum map. -/

lemma recovered_0 (x : Eι) (z : E) :
    inner ℝ (toLp 2 (fun _ : ι ↦ z)) x = inner ℝ z (∑ i, x i) := by
  first
  | exact _root_.constant_tuple_inner_eq_sum_inner
  | exact _root_.constant_tuple_inner_eq_sum_inner (x := x) (z := z)
  | solve | apply _root_.constant_tuple_inner_eq_sum_inner <;> assumption

#print axioms recovered_0

lemma recovered_1 (z : E) :
    ‖(toLp 2 (fun _ : ι ↦ z) : Eι)‖ ^ (2 : ℕ) = (Fintype.card ι : ℝ) * ‖z‖ ^ (2 : ℕ) := by
  first
  | exact _root_.constant_tuple_norm_sq
  | exact _root_.constant_tuple_norm_sq (z := z)
  | solve | apply _root_.constant_tuple_norm_sq <;> assumption

#print axioms recovered_1

lemma recovered_2 (hcard : 0 < Fintype.card ι) (x : Eι) (z : E) :
    (∑ i,
      (x + toLp 2 (fun _ : ι ↦ (1 / (Fintype.card ι : ℝ)) • (z - ∑ j, x j)) : Eι) i) = z := by
  first
  | exact _root_.sum_average_shift_eq
  | exact _root_.sum_average_shift_eq (hcard := hcard) (x := x) (z := z)
  | solve | apply _root_.sum_average_shift_eq <;> assumption

#print axioms recovered_2

lemma recovered_3 (hcard : 0 < Fintype.card ι) (x u : Eι) :
    let δ : E := (1 / (Fintype.card ι : ℝ)) • ((∑ i, u i) - (∑ i, x i))
    ‖u - x‖ ^ (2 : ℕ) =
      ‖toLp 2 (fun _ : ι ↦ δ)‖ ^ (2 : ℕ) +
        ‖u - x - toLp 2 (fun _ : ι ↦ δ)‖ ^ (2 : ℕ) := by
  first
  | exact _root_.average_shift_norm_sq_split
  | exact _root_.average_shift_norm_sq_split (hcard := hcard) (x := x) (u := u)
  | solve | apply _root_.average_shift_norm_sq_split <;> assumption

#print axioms recovered_3

lemma recovered_4
    (g : E → EReal) (hcard : 0 < Fintype.card ι) (x : Eι) (z : E) :
    proximal_objective (((Fintype.card ι : ℝ) : EReal) • g) (∑ i, x i) z =
      (((Fintype.card ι : ℝ) : EReal) *
        proximal_objective (fun y : Eι ↦ g (∑ i, y i)) x
          (x + toLp 2 (fun _ : ι ↦ (1 / (Fintype.card ι : ℝ)) • (z - ∑ i, x i)))) := by
  first
  | exact _root_.scaled_objective_on_average_shift
  | exact _root_.scaled_objective_on_average_shift (g := g) (hcard := hcard) (x := x) (z := z)
  | solve | apply _root_.scaled_objective_on_average_shift <;> assumption

#print axioms recovered_4

lemma recovered_5
    (g : E → EReal) (hcard : 0 < Fintype.card ι) (x u : Eι) :
    proximal_objective (((Fintype.card ι : ℝ) : EReal) • g) (∑ i, x i) (∑ i, u i) ≤
      (((Fintype.card ι : ℝ) : EReal) *
        proximal_objective (fun y : Eι ↦ g (∑ i, y i)) x u) := by
  first
  | exact _root_.scaled_objective_le_along_sum_fiber
  | exact _root_.scaled_objective_le_along_sum_fiber (g := g) (hcard := hcard) (x := x) (u := u)
  | solve | apply _root_.scaled_objective_le_along_sum_fiber <;> assumption

#print axioms recovered_5

lemma recovered_6 (g : E → EReal) :
    (0 : E) ∈ prox[((0 : ℝ) : EReal) • g] 0 := by
  first
  | exact _root_.zero_mem_prox_zero_smul
  | exact _root_.zero_mem_prox_zero_smul (g := g)
  | solve | apply _root_.zero_mem_prox_zero_smul <;> assumption

#print axioms recovered_6

private lemma recovered_7
    (g : E → EReal) (hcard : 0 < Fintype.card ι) (x u : Eι)
    (hu : u ∈ prox[fun y : Eι ↦ g (∑ i, y i)] x) :
    (∑ i, u i) ∈ prox[((Fintype.card ι : ℝ) : EReal) • g] (∑ i, x i) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_16.0.pullback_minimizer_maps_to_scaled_minimizer")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_16.0.pullback_minimizer_maps_to_scaled_minimizer") (g := g) (hcard := hcard) (x := x) (u := u) (hu := hu)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_16.0.pullback_minimizer_maps_to_scaled_minimizer") <;> assumption

#print axioms recovered_7

lemma recovered_8
    (g : E → EReal) (hg_proper : IsProperExtendedRealFunction g)
    (hcard : 0 < Fintype.card ι) (x u : Eι)
    (hu : u ∈ prox[fun y : Eι ↦ g (∑ i, y i)] x) :
    u = x + toLp 2 (fun _ : ι ↦ (1 / (Fintype.card ι : ℝ)) • ((∑ i, u i) - (∑ i, x i))) := by
  first
  | exact _root_.pullback_minimizer_eq_average_shift
  | exact _root_.pullback_minimizer_eq_average_shift (g := g) (hg_proper := hg_proper) (hcard := hcard) (x := x) (u := u) (hu := hu)
  | solve | apply _root_.pullback_minimizer_eq_average_shift <;> assumption

#print axioms recovered_8

theorem recovered_9
    (g : E → EReal) (hg_proper : IsProperExtendedRealFunction g) (x : Eι) :
    prox[fun y : Eι ↦ g (∑ i, y i)] x =
      (fun z : E ↦
        x + toLp 2 (fun _ : ι ↦ (1 / (Fintype.card ι : ℝ)) • (z - ∑ i, x i))) ''
        prox[((Fintype.card ι : ℝ) : EReal) • g] (∑ i, x i) := by
  first
  | exact _root_.proximal_mapping_sum_precompose_eq_image
  | exact _root_.proximal_mapping_sum_precompose_eq_image (g := g) (hg_proper := hg_proper) (x := x)
  | solve | apply _root_.proximal_mapping_sum_precompose_eq_image <;> assumption

#print axioms recovered_9
end


end


end Recovery_F_8b390a027cb08c20e2125674
