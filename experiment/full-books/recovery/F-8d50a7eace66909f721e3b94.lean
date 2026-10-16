import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Algorithm_8_16
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_8d50a7eace66909f721e3b94




-- Declarations for this item will be appended below by the statement pipeline.

universe u v

section

variable {Source : Type u} {Link : Type v}

/- Algorithm 8.16 is `source-facing`: the textbook specifies the NUM dual projected subgradient
iteration itself, with explicit per-source scalar argmax updates and the coordinatewise positive
part update for link prices. The existing owner abstraction for the induced link load is already
available as `network_link_load` from Definition 8.25, so the new public API keeps only the
source-rate objective, the one-step link-price update, the recursive price sequence, and the
derived source-rate iterate. The argmax condition in step (A) is recorded separately by an
admissibility predicate on the source-rate selection rule rather than being hidden behind a
noncanonical choice operator. -/

/-  The scalar objective maximized by source `s` in the NUM dual update, namely
`x_s ↦ u_s(x_s) - (∑_{ℓ ∈ L(s)} λ_ℓ) x_s`. -/

def recovered_0
    (u : Source → ℝ → ℝ) (linksUsedBySource : Source → Finset Link)
    (lam : Link → NNReal) (s : Source) : ℝ → ℝ :=
  fun x ↦ u s x - Finset.sum (linksUsedBySource s) (fun ℓ ↦ (lam ℓ : ℝ)) * x

-- Proof sketch: unfold `network_utility_source_rate_objective`; evaluation at `x` is exactly the
-- utility term `u s x` minus the route-price sum `∑ ℓ ∈ L(s), λ_ℓ` multiplied by `x`.
/-  Evaluating `network_utility_source_rate_objective u linksUsedBySource lam s` at `x` gives the
NUM source-rate objective `u_s(x) - (∑_{ℓ ∈ L(s)} λ_ℓ) x`. -/

example : @recovered_0 = @_root_.network_utility_source_rate_objective := rfl
#print axioms recovered_0

@[simp] theorem recovered_1
    (u : Source → ℝ → ℝ) (linksUsedBySource : Source → Finset Link)
    (lam : Link → NNReal) (s : Source) (x : ℝ) :
    network_utility_source_rate_objective u linksUsedBySource lam s x =
      u s x - Finset.sum (linksUsedBySource s) (fun ℓ ↦ (lam ℓ : ℝ)) * x := by
  first
  | exact _root_.network_utility_source_rate_objective_apply
  | exact _root_.network_utility_source_rate_objective_apply (u := u) (linksUsedBySource := linksUsedBySource) (lam := lam) (s := s) (x := x)
  | solve | apply _root_.network_utility_source_rate_objective_apply <;> assumption

#print axioms recovered_1

def recovered_2
    (u : Source → ℝ → ℝ) (linksUsedBySource : Source → Finset Link)
    (I : Source → Set ℝ) (α : ℕ → ℝ) (xSel : (Link → NNReal) → Source → ℝ) : Prop :=
  (∀ k : ℕ, 0 < α k) ∧
    ∀ lam : Link → NNReal, ∀ s : Source,
      IsMaxOn (network_utility_source_rate_objective u linksUsedBySource lam s) (I s) (xSel lam s)


example : @recovered_2 = @_root_.network_utility_dual_projected_subgradient_method_is_admissible := rfl
#print axioms recovered_2
section

variable [Fintype Source] [DecidableEq Link]

/-  The one-step link-price update
`λ_ℓ^+ = [λ_ℓ + α (∑_{s ∈ S(ℓ)} x_s - c_ℓ)]_+` from the NUM dual projected subgradient method. -/

def recovered_3
    (linksUsedBySource : Source → Finset Link) (c : Link → ℝ)
    (α : ℝ) (lam : Link → NNReal) (x : Source → ℝ) : Link → NNReal :=
  fun ℓ ↦ Real.toNNReal ((lam ℓ : ℝ) + α * (network_link_load linksUsedBySource x ℓ - c ℓ))

-- Proof sketch: unfold `network_utility_link_price_update`; the `ℓ`-th coordinate is the
-- coordinatewise positive part of the current price plus the stepsize times the excess load
-- `∑_{s ∈ S(ℓ)} x_s - c_ℓ`.
/-  Evaluating `network_utility_link_price_update linksUsedBySource c α lam x` at `ℓ` returns the
positive-part link-price update for that link. -/

example : @recovered_3 = @_root_.network_utility_link_price_update := rfl
#print axioms recovered_3

@[simp] theorem recovered_4
    (linksUsedBySource : Source → Finset Link) (c : Link → ℝ)
    (α : ℝ) (lam : Link → NNReal) (x : Source → ℝ) (ℓ : Link) :
    network_utility_link_price_update linksUsedBySource c α lam x ℓ =
      Real.toNNReal ((lam ℓ : ℝ) + α * (network_link_load linksUsedBySource x ℓ - c ℓ)) := by
  first
  | exact _root_.network_utility_link_price_update_apply
  | exact _root_.network_utility_link_price_update_apply (linksUsedBySource := linksUsedBySource) (c := c) (α := α) (lam := lam) (x := x) (ℓ := ℓ)
  | solve | apply _root_.network_utility_link_price_update_apply <;> assumption

#print axioms recovered_4

def recovered_5
    (linksUsedBySource : Source → Finset Link) (c : Link → ℝ)
    (α : ℕ → ℝ) (xSel : (Link → NNReal) → Source → ℝ) : ℕ → Link → NNReal
  | 0 => 0
  | k + 1 =>
      let lamk := network_utility_dual_projected_subgradient_method linksUsedBySource c α xSel k
      let xk := xSel lamk
      network_utility_link_price_update linksUsedBySource c (α k) lamk xk

/-  The source-rate vector `x^k` selected from step (A) at the current link-price iterate `λ^k`.
-/

example : @recovered_5 = @_root_.network_utility_dual_projected_subgradient_method := by
  funext Source Link instFin instDec routes c gamma xSel k
  cases k <;> rfl
#print axioms recovered_5

def recovered_6
    (linksUsedBySource : Source → Finset Link) (c : Link → ℝ)
    (α : ℕ → ℝ) (xSel : (Link → NNReal) → Source → ℝ) (k : ℕ) : Source → ℝ :=
  xSel (network_utility_dual_projected_subgradient_method linksUsedBySource c α xSel k)


example : @recovered_6 = @_root_.network_utility_dual_projected_subgradient_source_rate_iterate := rfl
#print axioms recovered_6
section

variable (linksUsedBySource : Source → Finset Link) (c : Link → ℝ)
variable (α : ℕ → ℝ) (xSel : (Link → NNReal) → Source → ℝ)

local notation "lam[" k "]" =>
  network_utility_dual_projected_subgradient_method linksUsedBySource c α xSel k

local notation "x[" k "]" =>
  network_utility_dual_projected_subgradient_source_rate_iterate linksUsedBySource c α xSel k

-- Proof sketch: unfold the recursive definition of
-- `network_utility_dual_projected_subgradient_method` at `0`.
/-  The NUM dual projected-subgradient link-price sequence starts from the zero multiplier vector.
-/

@[simp] theorem recovered_7 :
    lam[0] = 0 := by
  first
  | exact _root_.network_utility_dual_projected_subgradient_method_zero
  | solve | apply _root_.network_utility_dual_projected_subgradient_method_zero <;> assumption

#print axioms recovered_7

@[simp] theorem recovered_8 (k : ℕ) :
    x[k] = xSel lam[k] := by
  first
  | exact _root_.network_utility_dual_projected_subgradient_source_rate_iterate_eq
  | exact _root_.network_utility_dual_projected_subgradient_source_rate_iterate_eq (k := k)
  | solve | apply _root_.network_utility_dual_projected_subgradient_source_rate_iterate_eq <;> assumption

#print axioms recovered_8

theorem recovered_9 (k : ℕ) :
    lam[k + 1] =
      network_utility_link_price_update linksUsedBySource c (α k) lam[k] x[k] := by
  first
  | exact _root_.network_utility_dual_projected_subgradient_method_succ
  | exact _root_.network_utility_dual_projected_subgradient_method_succ (k := k)
  | solve | apply _root_.network_utility_dual_projected_subgradient_method_succ <;> assumption

#print axioms recovered_9

theorem recovered_10
    {u : Source → ℝ → ℝ} {I : Source → Set ℝ}
    (h : network_utility_dual_projected_subgradient_method_is_admissible
      u linksUsedBySource I α xSel)
    (k : ℕ) (s : Source) :
    IsMaxOn (network_utility_source_rate_objective u linksUsedBySource lam[k] s) (I s) (x[k] s) := by
  first
  | exact _root_.network_utility_dual_projected_subgradient_source_rate_iterate_isMaxOn
  | exact _root_.network_utility_dual_projected_subgradient_source_rate_iterate_isMaxOn (u := u) (I := I) (h := h) (k := k) (s := s)
  | solve | apply _root_.network_utility_dual_projected_subgradient_source_rate_iterate_isMaxOn <;> assumption

#print axioms recovered_10
end

end

section

variable (linksUsedBySource : Source → Finset Link)
variable (α : ℕ → ℝ) (xSel : (Link → NNReal) → Source → ℝ)

-- Proof sketch: unfold `network_utility_dual_projected_subgradient_method_is_admissible` and
-- read off the positivity clause for the stepsize sequence.
/-  Under the admissibility condition, every stepsize in the NUM dual projected subgradient
method is strictly positive. -/

theorem recovered_11
    {u : Source → ℝ → ℝ} {I : Source → Set ℝ}
    (h : network_utility_dual_projected_subgradient_method_is_admissible
      u linksUsedBySource I α xSel)
    (k : ℕ) :
    0 < α k := by
  first
  | exact _root_.network_utility_dual_projected_subgradient_method_stepsize_pos
  | exact _root_.network_utility_dual_projected_subgradient_method_stepsize_pos (u := u) (I := I) (h := h) (k := k)
  | solve | apply _root_.network_utility_dual_projected_subgradient_method_stepsize_pos <;> assumption

#print axioms recovered_11
end

end



end Recovery_F_8d50a7eace66909f721e3b94
