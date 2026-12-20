/-
Copyright (c) 2026 Wanli Ma, Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Wanli Ma, Zichen Wang
Source: https://github.com/wl-ma/MatDecompFormal
-/
import Mathlib.Order.WellFounded
import Mathlib.Data.Nat.Init
import Mathlib.Tactic.Push

/-!
# Well-founded induction by reduction

These principles combine strict descent, reconstruction, and transport, with base cases
specified by a predicate, minimality, or a natural-number measure bound.
The mapped-domain forms allow reductions on a subtype or another type mapping into the
ambient type, as in dimension-reducing arguments on a family of matrices.
-/

namespace MatDecompFormal.Framework

variable {X : Type*}

/--
`Transport r P` means that `P` is preserved in the forward direction along `r`.
If `r x y` and `P x`, then `P y`.
-/
def Transport (r : X → X → Prop) (P : X → Prop) : Prop :=
  ∀ (x y : X), r x y → P x → P y

/--
Prove `P` on all of `X` by well-founded induction on `rel`, with direct proofs on
`BaseSet`. For each other target `x`, find a reducible `y` related to `x` by `r y x`
whose slice `decompose hy` lies strictly below `x` in `rel`. Reconstruct `P y` from
the induction hypothesis on the slice, then transport it along `r y x`.
-/
theorem induction_by_reduction
    {rel : X → X → Prop} (hwf : WellFounded rel)
    (BaseSet : X → Prop)
    {r : X → X → Prop} {P : X → Prop}
    (h_trans : Transport r P)
    (IsReducible : X → Prop)
    (decompose : ∀ {x : X}, IsReducible x → X)
    (reconstruct : ∀ {x : X} (hx : IsReducible x), P (decompose hx) → P x)
    (prove_on_base : ∀ {x : X}, BaseSet x → P x)
    (reach_from_non_base : ∀ {x : X}, ¬ BaseSet x →
      ∃ y, ∃ (hy : IsReducible y), r y x ∧ rel (decompose hy) x)
    : ∀ (x : X), P x := by
  intro x_to_prove
  apply hwf.induction x_to_prove
  clear x_to_prove
  intro x ih
  by_cases h_is_base : BaseSet x
  · exact prove_on_base h_is_base
  · rcases reach_from_non_base h_is_base with ⟨y, hy, h_r_yx, h_rel_decompose⟩
    have p_decompose : P (decompose hy) := ih (decompose hy) h_rel_decompose
    have p_y : P y := reconstruct hy p_decompose
    exact h_trans y x h_r_yx p_y

/--
Prove `P` on `X` by reduction with base cases at the minimal elements of the
well-founded relation `rel`. Each target `x` with a predecessor must be reachable
along `r` from a reducible `y` whose slice lies strictly below `x` in `rel`.
Reconstruction at `y` and forward transport to `x` complete the step.
-/
theorem wellFounded_induction_via_reduction
    {rel : X → X → Prop} (hwf : WellFounded rel)
    {r : X → X → Prop} {P : X → Prop}
    (h_trans : Transport r P)
    (IsReducible : X → Prop)
    (decompose : ∀ {x : X}, IsReducible x → X)
    (reconstruct : ∀ {x : X} (hx : IsReducible x), P (decompose hx) → P x)
    (reachability : ∀ {x : X}, (∃ y, rel y x) →
      ∃ y, ∃ (hy : IsReducible y), r y x ∧ rel (decompose hy) x)
    (base_case : ∀ {x : X}, (¬ ∃ y, rel y x) → P x)
    : ∀ (x : X), P x := by
  apply induction_by_reduction hwf
    (BaseSet := fun x ↦ ¬ ∃ y, rel y x)
    h_trans IsReducible decompose reconstruct
    (prove_on_base := base_case)
    (reach_from_non_base := by
      intro x h_non_minimal
      push_neg at h_non_minimal
      exact reachability h_non_minimal)


/--
Prove `P` on `X` by induction on the natural-number measure `μ`, with base cases
at measure zero. For each target `x` of positive measure, reach `x` along `r` from
a sliceable `y` whose slice has measure strictly below `μ x`. Lift the slice proof
to `y` and transport it to `x`.
-/
theorem transformSliceInduction
    (μ : X → Nat)
    (P : X → Prop)
    {r : X → X → Prop}
    (h_trans : Transport r P)
    (IsSliceable : X → Prop)
    (slice : ∀ {x : X}, IsSliceable x → X)
    (lift_from_slice : ∀ {x : X} (hx : IsSliceable x), P (slice hx) → P x)
    (reach_metric : ∀ {x : X}, μ x > 0 →
      ∃ y, ∃ (hy : IsSliceable y), r y x ∧ μ (slice hy) < μ x)
    (base_metric : ∀ {x : X}, μ x = 0 → P x)
    : ∀ (x : X), P x := by
  apply induction_by_reduction (WellFounded.onFun wellFounded_lt)
    (BaseSet := fun x ↦ μ x = 0)
    (h_trans := h_trans)
    (IsReducible := IsSliceable)
    (decompose := slice)
    (reconstruct := lift_from_slice)
    (prove_on_base := base_metric)
    (reach_from_non_base := by
      intro x h_non_base
      have h_mu_pos : μ x > 0 := Nat.pos_of_ne_zero h_non_base
      exact reach_metric h_mu_pos)

variable {X : Type*}

/--
Prove `P` on `X` by induction on the natural-number measure `μ`, with base cases
at or below the threshold `μ_base`. For each target `x` above the threshold, reach
`x` along `r` from a sliceable `y` whose slice has measure strictly below `μ x`.
Lift the slice proof to `y` and transport it to `x`.
-/
theorem transformSliceInductionGeneral
    (μ : X → Nat) (μ_base : Nat)
    (P : X → Prop)
    {r : X → X → Prop}
    (h_trans : Transport r P)
    (IsSliceable : X → Prop)
    (slice : ∀ {x : X}, IsSliceable x → X)
    (lift_from_slice : ∀ {x : X} (hx : IsSliceable x), P (slice hx) → P x)
    (reach_metric : ∀ {x : X}, μ x > μ_base →
      ∃ y, ∃ (hy : IsSliceable y), r y x ∧ μ (slice hy) < μ x)
    (base_metric : ∀ {x : X}, μ x ≤ μ_base → P x)
    : ∀ (x : X), P x := by
  apply induction_by_reduction (WellFounded.onFun wellFounded_lt)
    (BaseSet := fun x ↦ μ x ≤ μ_base)
    (h_trans := h_trans)
    (IsReducible := IsSliceable)
    (decompose := slice)
    (reconstruct := lift_from_slice)
    (prove_on_base := base_metric)
    (reach_from_non_base := by
      intro x h_non_base
      have h_mu_pos : μ x > μ_base := Nat.lt_of_not_ge h_non_base
      exact reach_metric h_mu_pos)


/--
Prove `P` on the ambient type `X` by induction on the natural-number measure `μ`,
using reductions on a type `SubX` with an arbitrary map `toX : SubX → X`, such as
a subtype inclusion. The domain predicate `P_sub` is equivalent to `P` along `toX`.

The base cases are points outside the image of `toX` and points of measure at most
`μ_base`. For a target `x_sub` with `μ (toX x_sub) > μ_base`, reachability gives a
sliceable `y_sub` with `r_sub y_sub x_sub` whose slice in `X` has measure strictly
below `μ (toX x_sub)`. Lift the slice proof to `P_sub y_sub` and transport it
forward to `P_sub x_sub`.
-/
theorem induction_on_subtype
    (SubX : Type*) (toX : SubX → X)
    (μ : X → Nat) (μ_base : Nat)
    (P : X → Prop)
    (P_sub : SubX → Prop)
    (P_compat : ∀ (x_sub : SubX), P_sub x_sub ↔ P (toX x_sub))
    (r_sub : SubX → SubX → Prop)
    (IsSliceable_sub : SubX → Prop)
    (slice_sub : ∀ (x_sub : SubX), IsSliceable_sub x_sub → X)
    (transport_sub : Transport r_sub P_sub)
    (lift_from_slice_sub : ∀ (x_sub : SubX) (hx : IsSliceable_sub x_sub),
                           P (slice_sub x_sub hx) → P_sub x_sub)
    (reach_sub : ∀ (x_sub : SubX), μ (toX x_sub) > μ_base →
                 Σ' (y_sub : SubX), Σ' (hy : IsSliceable_sub y_sub),
                   r_sub y_sub x_sub ∧ μ (slice_sub y_sub hy) < μ (toX x_sub))
    (base_univ :
      ∀ (x : X), (∀ (x_sub : SubX), toX x_sub ≠ x) ∨ μ x ≤ μ_base → P x)
    : ∀ (x : X), P x := by
  refine (WellFounded.fix (InvImage.wf μ wellFounded_lt) (C := fun _ => P _) ?_)
  intro x ih
  by_cases h_in_sub : ∃ (x_sub : SubX), toX x_sub = x
  · rcases h_in_sub with ⟨x_sub, rfl⟩
    -- Prove P (toX x_sub) via the subtype predicate P_sub.
    have hP_sub : P_sub x_sub := by
      by_cases h_mu : μ (toX x_sub) > μ_base
      · rcases reach_sub x_sub h_mu with ⟨y_sub, hy, h_r, h_prog⟩
        let slice_obj := slice_sub y_sub hy
        have h_slice_p : P slice_obj := ih slice_obj h_prog
        have h_y_p : P_sub y_sub := lift_from_slice_sub y_sub hy h_slice_p
        exact transport_sub _ _ h_r h_y_p
      · -- Subtype base case: use base_univ, then convert by compatibility.
        have hP : P (toX x_sub) :=
          base_univ (toX x_sub) (Or.inr (le_of_not_gt h_mu))
        exact (P_compat x_sub).2 hP
    exact (P_compat x_sub).1 hP_sub
  · -- Universe base case
    -- Convert `¬ ∃ x_sub, toX x_sub = x` into the required universal form
    have h_forall : ∀ (x_sub : SubX), toX x_sub ≠ x := by
      intro x_sub hx
      exact h_in_sub ⟨x_sub, hx⟩
    exact base_univ x (Or.inl h_forall)

variable {α : Type*}
/--
Prove `P` on `X` by induction on a measure `μ : X → α` with well-founded relation
`relα`. Reductions act on a type `SubX` with an arbitrary map `toX : SubX → X`,
such as a subtype inclusion, and `P_sub` is equivalent to `P` along `toX`.

The base cases are points outside the image of `toX` and points satisfying
`BaseSet`. For a target `x_sub` with `toX x_sub` outside `BaseSet`, reachability
gives a sliceable `y_sub` with `r_sub y_sub x_sub` whose slice in `X` has measure
below `μ (toX x_sub)` in `relα`. Lift the slice proof to `P_sub y_sub` and
transport it forward to `P_sub x_sub`.
-/
theorem induction_on_subtype'
    (SubX : Type*) (toX : SubX → X)
    (μ : X → α) (relα : α → α → Prop) (hwf : WellFounded relα)
    (P : X → Prop)
    (P_sub : SubX → Prop)
    (P_compat : ∀ (x_sub : SubX), P_sub x_sub ↔ P (toX x_sub))
    (r_sub : SubX → SubX → Prop)
    (IsSliceable_sub : SubX → Prop)
    (slice_sub : ∀ (x_sub : SubX), IsSliceable_sub x_sub → X)
    (transport_sub :
      ∀ {x_sub y_sub}, r_sub y_sub x_sub → P_sub y_sub → P_sub x_sub)
    (lift_from_slice_sub :
      ∀ (x_sub : SubX) (hx : IsSliceable_sub x_sub),
        P (slice_sub x_sub hx) → P_sub x_sub)
    (BaseSet : X → Prop)
    (reach_sub :
      ∀ (x_sub : SubX), ¬ BaseSet (toX x_sub) →
        Σ' (y_sub : SubX), Σ' (hy : IsSliceable_sub y_sub),
          r_sub y_sub x_sub ∧ relα (μ (slice_sub y_sub hy)) (μ (toX x_sub)))
    (base_univ :
      ∀ (x : X), (∀ (x_sub : SubX), toX x_sub ≠ x) ∨ BaseSet x → P x)
    : ∀ (x : X), P x := by
  classical
  -- Well-founded recursion on the inv-image relation `InvImage relα μ` on `X`.
  refine
    (WellFounded.fix (InvImage.wf (f := μ) hwf) (C := fun _ => P _) ?_)
  intro x ih

  by_cases h_in_sub : ∃ (x_sub : SubX), toX x_sub = x
  · rcases h_in_sub with ⟨x_sub, rfl⟩

    have hP_sub : P_sub x_sub := by
      by_cases h_base : BaseSet (toX x_sub)
      · -- Subtype base case: use `base_univ`, then convert via `P_compat`.
        have hP : P (toX x_sub) := base_univ (toX x_sub) (Or.inr h_base)
        exact (P_compat x_sub).2 hP
      · -- Non-base: use `reach_sub`, then recurse on the slice.
        rcases reach_sub x_sub h_base with ⟨y_sub, hy, h_r, h_prog⟩
        let slice_obj := slice_sub y_sub hy
        have h_slice_p : P slice_obj := ih slice_obj h_prog
        have h_y_p : P_sub y_sub := lift_from_slice_sub y_sub hy h_slice_p
        exact transport_sub h_r h_y_p

    exact (P_compat x_sub).1 hP_sub
  · -- Universe base case: not in the subtype, so discharge with `base_univ`.
    have h_forall : ∀ (x_sub : SubX), toX x_sub ≠ x := by
      intro x_sub hx
      exact h_in_sub ⟨x_sub, hx⟩
    exact base_univ x (Or.inl h_forall)

end MatDecompFormal.Framework
