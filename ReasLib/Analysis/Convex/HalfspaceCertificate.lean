/-
Project repository: https://github.com/optpku/ReasLib
-/

module

/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yunfei Zhang, Yunxi Duan, Zaiwen Wen
-/

public import ReasLib.Analysis.Convex.HalfspaceSystem
import ReasLib.Analysis.Convex.Cone.HalfspaceEpigraph
import ReasLib.Analysis.Convex.Cone.VerticalClosedness
import ReasLib.Analysis.Convex.Cone.VerticalCombination
import Mathlib.Tactic.Linarith

/-!
# Finite certificates for half-space containment

In dimension n, a half-space containing the feasible set of a
half-space system can be certified by a nonnegative combination of
at most n constraints. The combination gives the desired normal
and a right-hand side at most the desired bound. Equivalently, a
subsystem indexed by n constraints suffices for containment.

The results assume a nonempty, closed, bounded set of constraint
pairs that excludes zero and a full-dimensional feasible set.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 17.
-/

public section

open scoped BigOperators Matrix
open Topology

/-- Dual Carathéodory for half-spaces. For a nonempty closed bounded set of constraint
pairs excluding zero with a full-dimensional feasible set, `r.set` contains the feasible set
if and only if at most `n` constraint pairs with nonnegative coefficients yield the normal
`r.xStar` and a weighted offset at most `r.muStar`. -/
theorem HalfspaceRep.contains_system_iff_exists_conic_certificate
    {n : Nat} (Sstar : Set ((Fin n → Real) × Real)) (hSstar_ne : Sstar.Nonempty)
    (hSstar_closed : IsClosed Sstar) (hSstar_bdd : Bornology.IsBounded Sstar)
    (hSstar0 : (0 : (Fin n → Real) × Real) ∉ Sstar)
    (hC_dim :
      Module.finrank Real
          (affineSpan Real (intersectionOfHalfspaces (n := n) Sstar)).direction = n)
    (r : HalfspaceRep n) :
    r.set ⊇ intersectionOfHalfspaces (n := n) Sstar ↔
      ∃ m : Nat, m ≤ n ∧
        ∃ (p : Fin m → (Fin n → Real) × Real) (lam : Fin m → Real),
          (∀ i, p i ∈ Sstar) ∧ (∀ i, 0 ≤ lam i) ∧
            (∑ i, lam i • (p i).1 = r.xStar) ∧ (∑ i, lam i * (p i).2 ≤ r.muStar) := by
  classical
  let C : Set (Fin n → Real) := intersectionOfHalfspaces (n := n) Sstar
  have hC_ne : C ≠ (∅ : Set (Fin n → Real)) :=
    intersectionOfHalfspaces_ne_empty_of_full_dim (n := n) (Sstar := Sstar) hC_dim r
  constructor
  · intro hsup
    have hmem_closure :
        (r.xStar, r.muStar) ∈ closure (coneK (n := n) Sstar) :=
      halfspace_contains_intersectionOfHalfspaces_imp_mem_closure_coneK (n := n)
        (Sstar := Sstar) hC_ne r hsup
    have hclosedK : IsClosed (coneK (n := n) Sstar) :=
      isClosed_coneK_of_closed_bounded_full_dim (n := n) (Sstar := Sstar) hSstar_ne
        hSstar_closed hSstar_bdd hSstar0 hC_ne hC_dim
    have hmemK : (r.xStar, r.muStar) ∈ coneK (n := n) Sstar := by
      simpa [hclosedK.closure_eq] using hmem_closure
    rcases
        mem_coneK_imp_exists_conicCombination_le (n := n) (Sstar := Sstar) (xStar := r.xStar)
          (muStar := r.muStar) hC_ne hmemK with
      ⟨m, hm, p, lam0, lam, hp, hlam0, hlam, hEq⟩
    have hcomp :
        r.xStar = ∑ i, lam i • (p i).1 ∧ r.muStar ≥ ∑ i, lam i * (p i).2 :=
      conicCombination_components (n := n) (xStar := r.xStar) (muStar := r.muStar) (p := p)
        (lam0 := lam0) (lam := lam) hlam0 hEq
    rcases hcomp with ⟨hx, hmu⟩
    refine ⟨m, hm, p, lam, hp, hlam, ?_, ?_⟩
    · exact hx.symm
    · linarith [hmu]
  · rintro ⟨m, hm, p, lam, hp, hlam, hx, hmu⟩
    have hforall : ∀ x ∈ C, x ⬝ᵥ r.xStar ≤ r.muStar := by
      intro x hxC
      have hineq :
          x ⬝ᵥ (∑ i, lam i • (p i).1) ≤ ∑ i, lam i * (p i).2 :=
        conicSum_snd_nonneg_of_mem_intersectionOfHalfspaces (n := n) (Sstar := Sstar)
          (x0 := x) hxC p lam hp hlam
      have hineq' : x ⬝ᵥ r.xStar ≤ ∑ i, lam i * (p i).2 := by
        simpa [hx] using hineq
      exact le_trans hineq' hmu
    exact (halfspaceRep_set_superset_iff_forall_dot_le (C := C) (r := r)).2 hforall

/-- Pad a finite family of half-spaces without changing the intersection inclusion. -/
private lemma exists_fin_n_family_padding_iInter_subset {n m : Nat} {α β : Type}
    (hm : m ≤ n) (p : Fin m → α) (a0 : α)
    (P : α → Prop) (H : α → Set β) (R : Set β)
    (hp : ∀ i, P (p i)) (ha0 : P a0)
    (hsubset : (⋂ i : Fin m, H (p i)) ⊆ R) :
    ∃ q : Fin n → α, (∀ i, P (q i)) ∧ (⋂ i : Fin n, H (q i)) ⊆ R := by
  classical
  let q : Fin n → α := fun i =>
    if h : (i.1 < m) then p ⟨i.1, h⟩ else a0
  have hqP : ∀ i, P (q i) := by
    intro i
    by_cases h : (i.1 < m)
    ·
      have := hp ⟨i.1, h⟩
      simpa [q, h] using this
    ·
      simpa [q, h] using ha0
  refine ⟨q, hqP, ?_⟩
  intro x hx
  have hx' : ∀ i : Fin n, x ∈ H (q i) := by
    simpa [Set.mem_iInter] using hx
  have hx_m : x ∈ ⋂ i : Fin m, H (p i) := by
    refine Set.mem_iInter.mpr ?_
    intro j
    have hxj : x ∈ H (q (Fin.castLE hm j)) := hx' (Fin.castLE hm j)
    have hqcast : q (Fin.castLE hm j) = p j := by
      simp [q]
    simpa [hqcast] using hxj
  exact hsubset hx_m

/-- For a nonempty closed bounded set of constraint pairs excluding zero with a
full-dimensional feasible set, `r.set` contains the feasible set if and only if the intersection
of `n` selected half-spaces is contained in `r.set`. The selection may repeat constraints. -/
theorem HalfspaceRep.contains_system_iff_exists_fin_subsystem
    {n : Nat} (Sstar : Set ((Fin n → Real) × Real)) (hSstar_ne : Sstar.Nonempty)
    (hSstar_closed : IsClosed Sstar) (hSstar_bdd : Bornology.IsBounded Sstar)
    (hSstar0 : (0 : (Fin n → Real) × Real) ∉ Sstar)
    (hC_dim :
      Module.finrank Real
          (affineSpan Real (intersectionOfHalfspaces (n := n) Sstar)).direction = n)
    (r : HalfspaceRep n) :
    r.set ⊇ intersectionOfHalfspaces (n := n) Sstar ↔
      ∃ p : Fin n → (Fin n → Real) × Real,
        (∀ i, p i ∈ Sstar) ∧
          (⋂ i : Fin n, {x : Fin n → Real | x ⬝ᵥ (p i).1 ≤ (p i).2}) ⊆ r.set := by
  classical
  constructor
  · intro hsup
    rcases hSstar_ne with ⟨p0, hp0⟩
    rcases
        (HalfspaceRep.contains_system_iff_exists_conic_certificate
            (n := n) (Sstar := Sstar) ⟨p0, hp0⟩ hSstar_closed hSstar_bdd hSstar0 hC_dim r).1
          hsup with
      ⟨m, hm, p, lam, hp, hlam, hx, hmu⟩
    have hsubset :
        (⋂ i : Fin m, {x : Fin n → Real | x ⬝ᵥ (p i).1 ≤ (p i).2}) ⊆ r.set :=
      HalfspaceRep.iInter_subset_of_conic_certificate r p lam hlam hx hmu
    rcases
        exists_fin_n_family_padding_iInter_subset (n := n) (m := m) (hm := hm) (p := p) (a0 := p0)
          (P := fun q => q ∈ Sstar)
          (H := fun q => {x : Fin n → Real | x ⬝ᵥ q.1 ≤ q.2}) (R := r.set) hp hp0 hsubset with
      ⟨q, hqmem, hqsubset⟩
    exact ⟨q, hqmem, hqsubset⟩
  · rintro ⟨p, hp, hsubset⟩
    have hsubset' :
        intersectionOfHalfspaces (n := n) Sstar ⊆
          (⋂ i : Fin n, {x : Fin n → Real | x ⬝ᵥ (p i).1 ≤ (p i).2}) :=
      intersectionOfHalfspaces_subset_iInter_of_mem (n := n) (Sstar := Sstar) p hp
    exact Set.Subset.trans hsubset' hsubset
