/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Siyuan Shao, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate.DomainSupport
public import Mathlib.Analysis.Normed.Group.Bounded
import ReasLib.Analysis.Convex.FunctionClosure
import ReasLib.Analysis.Convex.HyperplaneSeparation
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Co-finiteness and finiteness of the conjugate

A closed proper convex function on a finite real coordinate space is co-finite
when its recession function is positive infinity in every nonzero direction.
A bounded effective domain implies co-finiteness, and a closed convex function
is co-finite exactly when its Fenchel conjugate is finite everywhere.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 13.
-/

public section

namespace ERealConvex

/-- A closed proper convex function is co-finite when its recession function is
positive infinity in every nonzero direction. -/
@[expose] def IsCofinite {n : ℕ} (f : (Fin n → ℝ) → EReal) : Prop :=
  ERealFunction.ClosedConvexFunction f ∧ ProperConvexFunctionOn Set.univ f ∧
    ∀ y : Fin n → ℝ, y ≠ 0 → recessionFunctionEReal f y = ⊤

/-- A nonempty bounded set cannot contain every forward iterate of a nonzero translation. -/
private theorem exists_mem_add_not_mem_of_isBounded {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Set E}
    (hbounded : Bornology.IsBounded D) (hne : D.Nonempty) {y : E} (hy : y ≠ 0) :
    ∃ x ∈ D, x + y ∉ D := by
  classical
  by_contra h
  push Not at h
  obtain ⟨x₀, hx₀⟩ := hne
  have hiter (m : ℕ) : x₀ + m • y ∈ D := by
    induction m with
    | zero => simpa using hx₀
    | succ m ih =>
        rw [succ_nsmul, ← add_assoc]
        exact h _ ih
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbounded
  have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  obtain ⟨m, hm⟩ := exists_nat_gt ((C + ‖x₀‖) / ‖y‖)
  have hnorm : ‖m • y‖ ≤ C + ‖x₀‖ := by
    calc
      ‖m • y‖ = ‖(x₀ + m • y) - x₀‖ := by rw [add_sub_cancel_left]
      _ ≤ ‖x₀ + m • y‖ + ‖x₀‖ := norm_sub_le _ _
      _ ≤ C + ‖x₀‖ := add_le_add (hC _ (hiter m)) le_rfl
  rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg m)]
    at hnorm
  exact (not_lt_of_ge hnorm) ((div_lt_iff₀ hypos).1 hm)

/-- A closed proper convex function with bounded effective domain is co-finite. -/
theorem isCofinite_of_isBounded_effectiveDomain {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (hclosed : ERealFunction.ClosedConvexFunction f)
    (hproper : ProperConvexFunctionOn Set.univ f)
    (hbounded : Bornology.IsBounded (effective_domain f)) :
    IsCofinite f := by
  refine ⟨hclosed, hproper, fun y hy => ?_⟩
  have hne : (effective_domain f).Nonempty := by
    rw [← effectiveDomain_univ_eq_effective_domain]
    exact properConvexFunctionOn_effectiveDomain_nonempty hproper
  exact recessionFunctionEReal_eq_top_of_exists_not_mem f
    (exists_mem_add_not_mem_of_isBounded hbounded hne hy)

/-- If the conjugate of a closed convex function is finite everywhere, the original
function is proper. -/
private theorem proper_of_conjugate_finite {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hclosed : ERealFunction.ClosedConvexFunction f)
    (hfinite : effective_domain (fenchelConjugate f) = Set.univ ∧
      ∀ y : Fin n → ℝ, fenchelConjugate f y ≠ ⊥) :
    ProperConvexFunctionOn Set.univ f := by
  have hconv := (fenchelConjugate_closedConvex n f).2
  have hne : (effectiveDomain Set.univ (fenchelConjugate f)).Nonempty := by
    rw [effectiveDomain_univ_eq_effective_domain, hfinite.1]
    exact Set.univ_nonempty
  have hepi :=
    (nonempty_epigraph_iff_nonempty_effectiveDomain Set.univ (fenchelConjugate f)).2 hne
  exact (_root_.fenchelConjugate_proper_iff n f hclosed.1).1
    ⟨hconv, hepi, fun y _ => hfinite.2 y⟩

/-- The conjugate of a closed convex function has full effective domain and never
takes the value negative infinity exactly when the original function is co-finite. -/
theorem fenchelConjugate_finite_iff_isCofinite {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (hclosed : ERealFunction.ClosedConvexFunction f) :
    (effective_domain (fenchelConjugate f) = Set.univ ∧
        ∀ y : Fin n → ℝ, fenchelConjugate f y ≠ ⊥) ↔ IsCofinite f := by
  constructor
  · intro hfinite
    have hf := proper_of_conjugate_finite hclosed hfinite
    have hsupp := support_domain_conjugate_eq_recession f hf hclosed
    rw [hfinite.1] at hsupp
    refine ⟨hclosed, hf, fun y hy => ?_⟩
    rw [← hsupp]
    exact SupportFunction.coordinate_univ_eq_top_of_ne_zero hy
  · rintro ⟨hclosed, hf, hrec⟩
    have hfStar := _root_.proper_fenchelConjugate_of_proper n hf
    refine ⟨?_, fun y => hfStar.2.2 y (Set.mem_univ y)⟩
    by_cases hn : 0 < n
    · by_contra hne
      have hconv : Convex ℝ (effective_domain (fenchelConjugate f)) := by
        rw [← effectiveDomain_univ_eq_effective_domain]
        exact effectiveDomain_convex (fenchelConjugate_closedConvex n f).2
      obtain ⟨b, β, hb, hbound⟩ :=
        exists_closedHalfspace_superset_of_convex_ne_univ n _ hn hconv hne
      have hsupp : SupportFunction.coordinate (effective_domain (fenchelConjugate f)) b ≤ (β : EReal) :=
        (SupportFunction.coordinate_le_coe_iff _ b β).2 (fun _ hx => hbound hx)
      rw [support_domain_conjugate_eq_recession f hf hclosed, hrec b hb] at hsupp
      exact not_top_le_coe β hsupp
    · have hn0 := Nat.eq_zero_of_not_pos hn
      subst n
      obtain ⟨x₀, hx₀⟩ := properConvexFunctionOn_effectiveDomain_nonempty hfStar
      rw [effectiveDomain_univ_eq_effective_domain] at hx₀
      apply Set.eq_univ_of_forall
      intro x
      rwa [Subsingleton.elim x x₀]

/-- A finite convex function on real coordinates is co-finite, in the sense that its
recession function is positive infinity in every nonzero direction, exactly when the
Fenchel conjugate of its extended-real lift has only finite values. -/
theorem isCofinite_coe_iff_fenchelConjugate_finite {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (hf : ConvexOn ℝ Set.univ f) :
    IsCofinite (fun x => (f x : EReal)) ↔
      (effectiveDomain Set.univ (fenchelConjugate fun x => (f x : EReal)) = Set.univ ∧
        ∀ y, fenchelConjugate (fun x => (f x : EReal)) y ≠ ⊥) := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  have he : ConvexOn ℝ Set.univ (fun z => f (e z)) := by
    simpa [Function.comp_def] using hf.comp_linearMap e.toLinearMap
  have hc : ERealFunction.ClosedConvexFunction (fun x => (f x : EReal)) :=
    he.closedConvexFunction_coe_comp_toLp
  rw [effectiveDomain_univ_eq_effective_domain]
  exact (fenchelConjugate_finite_iff_isCofinite _ hc).symm

end ERealConvex
