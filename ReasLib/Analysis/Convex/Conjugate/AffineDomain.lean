/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Siyuan Shao, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate.DomainSupport
public import ReasLib.Analysis.Convex.RecessionFunction.Lineality
public import ReasLib.Analysis.Convex.SupportFunction.Affine

/-!
# Affine domains and recession linearity of Fenchel conjugates

The effective domain of the conjugate of a closed proper convex function is
affine exactly when the primal recession function is infinite outside its
linearity space. The span of the conjugate's recession linearity space is
orthogonal to the direction of the primal affine domain hull. For a closed
function the dual identity also holds, giving complementary dimension
formulas for the domain and lineality.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 13.
-/

public section

namespace ERealConvex

/-- The conjugate domain of a closed proper convex function is affine exactly when
recession is positive infinity outside the recession linearity space. -/
theorem exists_affineSubspace_conjugateDomain_iff_recession {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (hclosed : ERealFunction.ClosedConvexFunction f)
    (hproper : ProperConvexFunctionOn Set.univ f) :
    (∃ A : AffineSubspace ℝ (Fin n → ℝ), (A : Set (Fin n → ℝ)) =
        effective_domain (fenchelConjugate f)) ↔
      ∀ y : Fin n → ℝ, y ∉ ERealFunction.recessionLinearitySpace f →
        recessionFunctionEReal f y = ⊤ := by
  have hconv : Convex ℝ (effective_domain (fenchelConjugate f)) := by
    rw [← effectiveDomain_univ_eq_effective_domain]
    exact effectiveDomain_convex (fenchelConjugate_closedConvex n f).2
  have hne : (effective_domain (fenchelConjugate f)).Nonempty := by
    rw [← effectiveDomain_univ_eq_effective_domain]
    exact properConvexFunctionOn_effectiveDomain_nonempty
      (_root_.proper_fenchelConjugate_of_proper n hproper)
  rw [SupportFunction.exists_affineSubspace_iff_coordinate_symmetry hconv hne,
    support_domain_conjugate_eq_recession f hproper hclosed]
  constructor
  · intro hsym y hy
    by_contra htop
    exact hy ((ERealFunction.mem_recessionLinearitySpace_iff f y).2 ⟨htop, hsym y htop⟩)
  · intro htop y hy
    have hmem : y ∈ ERealFunction.recessionLinearitySpace f := by
      by_contra h
      exact hy (htop y h)
    exact ((ERealFunction.mem_recessionLinearitySpace_iff f y).1 hmem).2


/-- For a proper convex function on a finite real coordinate space, the span of the
recession linearity space of its Fenchel conjugate is the orthogonal complement of
the direction of the affine span of its effective domain. -/
theorem span_linearitySpace_conjugate_eq_orthogonal {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (hf : ProperConvexFunctionOn Set.univ f) :
    Submodule.span ℝ (ERealFunction.recessionLinearitySpace (fenchelConjugate f)) =
      orthogonalComplement n ((affineSpan ℝ (effective_domain f)).direction) := by
  have hne : (effective_domain f).Nonempty := by
    rw [← effectiveDomain_univ_eq_effective_domain]
    exact properConvexFunctionOn_effectiveDomain_nonempty hf
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · intro y hy
    have hy' := (mem_recessionLinearitySpace_fenchelConjugate_iff f hf y).1 hy
    exact (dotProduct_const_iff_mem_orthogonalComplement_affineSpan hne y).1
      (SupportFunction.exists_dotProduct_eq_const_of_coordinate_symmetry hne hy'.1 hy'.2)
  · intro y hy
    obtain ⟨μ, hμ⟩ := (dotProduct_const_iff_mem_orthogonalComplement_affineSpan hne y).2 hy
    have support_eq_of_const {p : Fin n → ℝ} {c : ℝ}
        (hc : ∀ x ∈ effective_domain f, dotProduct x p = c) :
        SupportFunction.coordinate (effective_domain f) p = (c : EReal) := by
      rw [SupportFunction.coordinate_apply]
      refine le_antisymm (sSup_le ?_) ?_
      · rintro _ ⟨x, hx, rfl⟩
        exact le_of_eq (congrArg (fun r : ℝ => (r : EReal)) (hc x hx))
      · obtain ⟨x, hx⟩ := hne
        exact le_sSup ⟨x, hx, congrArg (fun r : ℝ => (r : EReal)) (hc x hx)⟩
    have hsupp := support_eq_of_const hμ
    have hsupp_neg : SupportFunction.coordinate (effective_domain f) (-y) = ((-μ : ℝ) : EReal) :=
      support_eq_of_const (fun x hx => by rw [dotProduct_neg, hμ x hx])
    apply Submodule.subset_span
    exact (mem_recessionLinearitySpace_fenchelConjugate_iff f hf y).2 (by simp [hsupp, hsupp_neg])

/-- For a closed proper convex function on a finite real coordinate space, the direction
of the affine span of its Fenchel conjugate's effective domain is the orthogonal
complement of the span of the function's recession linearity space. -/
theorem direction_affineSpan_conjugateDomain_eq_orthogonal {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (hf : ProperConvexFunctionOn Set.univ f)
    (hclosed : ERealFunction.ClosedConvexFunction f) :
    (affineSpan ℝ (effective_domain (fenchelConjugate f))).direction =
      orthogonalComplement n (Submodule.span ℝ (ERealFunction.recessionLinearitySpace f)) := by
  have hbiconj := fenchelConjugate_biconjugate_eq_of_closedConvex n f hclosed.2 hclosed.1
    (fun x => hf.2.2 x (Set.mem_univ x))
  have hspan := span_linearitySpace_conjugate_eq_orthogonal (fenchelConjugate f)
    (_root_.proper_fenchelConjugate_of_proper n hf)
  rw [hbiconj] at hspan
  let dir := (affineSpan ℝ (effective_domain (fenchelConjugate f))).direction
  let L := Submodule.span ℝ (ERealFunction.recessionLinearitySpace f)
  change L = orthogonalComplement n dir at hspan
  change dir = orthogonalComplement n L
  have hle : dir ≤ orthogonalComplement n L := by
    intro v hv x hx
    rw [hspan] at hx
    exact (dotProduct_comm v x).trans (hx v hv)
  have hdir_le : Module.finrank ℝ dir ≤ n := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le (R := ℝ) dir
  have hfin := Submodule.finrank_coordinate_orthogonalComplement dir
  rw [← hspan] at hfin
  apply Submodule.eq_of_le_of_finrank_eq hle
  rw [Submodule.finrank_coordinate_orthogonalComplement]
  omega

/-- For a proper convex function on a finite real coordinate space, the span of the
conjugate's recession linearity space is the orthogonal complement of the affine direction
of the primal effective domain. If the function is closed,
the affine direction of the conjugate domain is the orthogonal complement of the span of
the primal recession linearity space. The conjugate linearity dimension and conjugate
domain dimension are respectively the ambient dimension minus the primal domain dimension
and the ambient dimension minus the primal linearity dimension. -/
theorem linearitySpace_conjugate_orthogonal_and_dimension {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (hf : ProperConvexFunctionOn Set.univ f) :
    let domF := effective_domain f
    let domFstar := effective_domain (fenchelConjugate f)
    (Submodule.span ℝ (ERealFunction.recessionLinearitySpace (fenchelConjugate f)) =
        orthogonalComplement n ((affineSpan ℝ domF).direction)) ∧
      (ERealFunction.ClosedConvexFunction f →
        (affineSpan ℝ domFstar).direction =
            orthogonalComplement n (Submodule.span ℝ (ERealFunction.recessionLinearitySpace f)) ∧
          (Module.finrank ℝ
              (Submodule.span ℝ (ERealFunction.recessionLinearitySpace (fenchelConjugate f))) =
            n - Module.finrank ℝ ((affineSpan ℝ domF).direction)) ∧
          (Module.finrank ℝ ((affineSpan ℝ domFstar).direction) =
            n - Module.finrank ℝ (Submodule.span ℝ (ERealFunction.recessionLinearitySpace f)))) := by
  dsimp
  have hspan := span_linearitySpace_conjugate_eq_orthogonal f hf
  refine ⟨hspan, fun hclosed => ?_⟩
  have hdir := direction_affineSpan_conjugateDomain_eq_orthogonal f hf hclosed
  refine ⟨hdir, ?_, ?_⟩
  · rw [hspan, Submodule.finrank_coordinate_orthogonalComplement]
  · rw [hdir, Submodule.finrank_coordinate_orthogonalComplement]

end ERealConvex
