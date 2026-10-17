import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_9
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_7c55427383e92aaf18123028

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name





-- Declarations for this item will be appended below by the statement pipeline.

universe u v

open Filter
open scoped Topology

section

variable {E : Type u} {ι : Type v}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [Finite ι] [Nonempty ι]

/- This item is `source-facing` in the chapter directional-derivative API. The owner
notions are `has_directional_derivative_at` and `directional_derivative` from Definition 3.8. The
active-index collection is auxiliary derived data, so this file keeps it inline in the theorem
statement instead of introducing a parallel public wrapper around the canonical active-index
subtype `{i : ι // f i x = ⨆ j : ι, f j x}`. The source-facing theorem below uses the textbook
proper/`effective_domain` assumptions, while the more general `finite_domain` formulation is kept
as a reusable companion helper. -/
recall has_directional_derivative_at
recall directional_derivative
recall effective_domain
recall finite_domain

-- Semantic recall note: no upstream mathlib theorem for this extended-real active-index max rule
-- surfaced in semantic search. The source proof uses the convergence identity
-- `t * ((fᵢ (x + t d) - fᵢ x) / t) + fᵢ x → fᵢ x`, so the formal statement records the needed
-- finite real-valued directional-derivative witnesses explicitly and keeps the `finite_domain`
-- variant as a companion generalization.

/-  Helper for Theorem 3.9: a branch with a finite directional derivative at an interior finite
domain point is right-continuous along the ray `x + t • d` as `t → 0⁺`. -/

private lemma recovered_0
    {g : E → EReal} {x d : E}
    (hx : x ∈ interior (finite_domain g))
    (hdir : ∃ ℓ : ℝ, has_directional_derivative_at g x d (ℓ : EReal)) :
    Tendsto (fun t : ℝ ↦ g (x + t • d)) (𝓝[>] (0 : ℝ)) (𝓝 (g x)) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_9.0.branch_tendsto_right_of_has_directional_derivative_at")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_9.0.branch_tendsto_right_of_has_directional_derivative_at") (g := g) (x := x) (d := d) (hx := hx) (hdir := hdir)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_9.0.branch_tendsto_right_of_has_directional_derivative_at") <;> assumption

#print axioms recovered_0
omit [Nonempty ι] in

private lemma recovered_1
    (f : ι → E → EReal) (x d : E)
    (hx : x ∈ ⋂ i : ι, interior (finite_domain (f i)))
    (hdir : ∀ i : ι, ∃ ℓ : ℝ, has_directional_derivative_at (f i) x d (ℓ : EReal))
    (i j : ι) (hi : f i x = ⨆ k : ι, f k x) (hj : f j x ≠ ⨆ k : ι, f k x) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), f j (x + t • d) < f i (x + t • d) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_9.0.eventually_inactive_lt_active_branch")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_9.0.eventually_inactive_lt_active_branch") (f := f) (x := x) (d := d) (hx := hx) (hdir := hdir) (i := i) (j := j) (hi := hi) (hj := hj)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_9.0.eventually_inactive_lt_active_branch") <;> assumption

#print axioms recovered_1

private lemma recovered_2
    (f : ι → E → EReal) (x d : E) {t : ℝ} (ht : 0 < t) :
    (((iSup fun i : {i : ι // f i x = ⨆ j : ι, f j x} ↦ f i.1 (x + t • d)) -
          (⨆ j : ι, f j x)) / (t : EReal))
      =
      iSup
        (fun i : {i : ι // f i x = ⨆ j : ι, f j x} ↦
          (f i.1 (x + t • d) - f i.1 x) / (t : EReal)) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_9.0.active_iSup_quotient_eq_iSup_quotients")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_9.0.active_iSup_quotient_eq_iSup_quotients") (f := f) (x := x) (d := d) (t := t) (ht := ht)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_9.0.active_iSup_quotient_eq_iSup_quotients") <;> assumption

#print axioms recovered_2

private lemma recovered_3
    (f : ι → E → EReal) (x d : E)
    (hx : x ∈ ⋂ i : ι, interior (finite_domain (f i)))
    (hdir : ∀ i : ι, ∃ ℓ : ℝ, has_directional_derivative_at (f i) x d (ℓ : EReal)) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      (⨆ i : ι, f i (x + t • d)) =
        iSup (fun i : {i : ι // f i x = ⨆ j : ι, f j x} ↦ f i.1 (x + t • d)) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_9.0.eventually_iSup_eq_iSup_active_branches")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_9.0.eventually_iSup_eq_iSup_active_branches") (f := f) (x := x) (d := d) (hx := hx) (hdir := hdir)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_9.0.eventually_iSup_eq_iSup_active_branches") <;> assumption

#print axioms recovered_3

private theorem recovered_4
    (f : ι → E → EReal) (x d : E)
    (hx : x ∈ ⋂ i : ι, interior (finite_domain (f i)))
    (hdir : ∀ i : ι, ∃ ℓ : ℝ, has_directional_derivative_at (f i) x d (ℓ : EReal)) :
    directional_derivative (fun y ↦ ⨆ i : ι, f i y) x d =
      iSup
        (fun i : {i : ι // f i x = ⨆ j : ι, f j x} ↦
          directional_derivative (f i) x d) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_9.0.directional_derivative_iSup_eq_iSup_active_indices_core")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_9.0.directional_derivative_iSup_eq_iSup_active_indices_core") (f := f) (x := x) (d := d) (hx := hx) (hdir := hdir)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_9.0.directional_derivative_iSup_eq_iSup_active_indices_core") <;> assumption

#print axioms recovered_4

theorem recovered_5
    (f : ι → E → EReal) (x d : E)
    (hproper : ∀ i : ι, IsProperExtendedRealFunction (f i))
    (hx : x ∈ ⋂ i : ι, interior (effective_domain (f i)))
    (hdir : ∀ i : ι, ∃ ℓ : ℝ, has_directional_derivative_at (f i) x d (ℓ : EReal)) :
    directional_derivative (fun y ↦ ⨆ i : ι, f i y) x d =
      iSup
        (fun i : {i : ι // f i x = ⨆ j : ι, f j x} ↦
          directional_derivative (f i) x d) := by
  first
  | exact _root_.directional_derivative_iSup_eq_iSup_active_indices_of_proper
  | exact _root_.directional_derivative_iSup_eq_iSup_active_indices_of_proper (f := f) (x := x) (d := d) (hproper := hproper) (hx := hx) (hdir := hdir)
  | solve | apply _root_.directional_derivative_iSup_eq_iSup_active_indices_of_proper <;> assumption

#print axioms recovered_5

theorem recovered_6
    (f : ι → E → EReal) (x d : E)
    (hx : x ∈ ⋂ i : ι, interior (finite_domain (f i)))
    (hdir : ∀ i : ι, ∃ ℓ : ℝ, has_directional_derivative_at (f i) x d (ℓ : EReal)) :
    directional_derivative (fun y ↦ ⨆ i : ι, f i y) x d =
      iSup
        (fun i :
          {i : ι // f i x = ⨆ j : ι, f j x} ↦
          directional_derivative (f i) x d) := by
  first
  | exact _root_.directional_derivative_iSup_eq_iSup_active_indices
  | exact _root_.directional_derivative_iSup_eq_iSup_active_indices (f := f) (x := x) (d := d) (hx := hx) (hdir := hdir)
  | solve | apply _root_.directional_derivative_iSup_eq_iSup_active_indices <;> assumption

#print axioms recovered_6
end



end Recovery_F_7c55427383e92aaf18123028
