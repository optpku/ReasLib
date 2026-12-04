/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@2ae8a0b0a2013b5f0bdd6a482d1872d2aa1a5462:ReasBook/Books/ConvexAnalysis_Rockafellar_1970/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Convex.Conjugate.Separable
public import ReasLib.Optimization.Duality.FenchelConstraints

/-!
# Fenchel duality for separable objectives on subspaces

The primal problem minimizes a sum of scalar closed proper convex functions
on a subspace. The dual problem minimizes the sum of their scalar Fenchel
conjugates on the orthogonal complement. If either feasible subspace meets
the relative interior of its objective's effective domain, the primal
infimum is the negative of the dual infimum, and the opposite problem
attains its infimum.

The Kuhn–Tucker conditions combine primal and dual subspace membership with
the requirement that each dual coordinate be a subgradient of the
corresponding scalar function at the primal coordinate.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 31.
-/

@[expose] public section

namespace ERealConvex

/-- The coordinatewise Kuhn-Tucker conditions for a separable convex objective over a subspace. -/
def SeparableSubspaceKuhnTucker {n : ℕ} (fFamily : Fin n → ℝ → EReal)
    (L : Submodule ℝ (Fin n → ℝ)) (x xStar : Fin n → ℝ) : Prop :=
  x ∈ (L : Set (Fin n → ℝ)) ∧
    xStar ∈ (orthogonalComplement n L : Set (Fin n → ℝ)) ∧
      ∀ j : Fin n, (x j, xStar j) ∈ scalarSubdifferentialGraph (fFamily j)

/-- The subspace duality statement of Corollary 31.4.2 specialized to a separable convex
objective `x ↦ ∑ᵢ fᵢ(xᵢ)`, with the dual objective written as the sum of the scalar conjugates and
the optimality condition written coordinatewise via the graphs of the scalar subdifferentials. -/
def SeparableSubspaceFenchelDuality {n : ℕ} (fFamily : Fin n → ℝ → EReal)
    (L : Submodule ℝ (Fin n → ℝ)) : Prop :=
  let f := separableSum fFamily
  let orthogonal := (orthogonalComplement n L : Set (Fin n → ℝ))
  let primal : EReal :=
    ⨅ x, f x + extendedIndicator (L : Set (Fin n → ℝ)) x
  let dual : EReal :=
    ⨅ xStar, separableConjugateSum fFamily xStar + extendedIndicator orthogonal xStar
  ((((∃ x : Fin n → ℝ,
          x ∈ (L : Set (Fin n → ℝ)) ∧
            x ∈ euclideanRelativeInterior_fin n
              (effectiveDomain (Set.univ : Set (Fin n → ℝ)) f)) ∨
        ∃ xStar : Fin n → ℝ,
          xStar ∈ orthogonal ∧
            xStar ∈ euclideanRelativeInterior_fin n
              (effectiveDomain (Set.univ : Set (Fin n → ℝ))
                (separableConjugateSum fFamily))) →
      primal = -dual) ∧
    ((∃ x : Fin n → ℝ,
        x ∈ (L : Set (Fin n → ℝ)) ∧
          x ∈ euclideanRelativeInterior_fin n
            (effectiveDomain (Set.univ : Set (Fin n → ℝ)) f)) →
      ∃ xStar : Fin n → ℝ,
        xStar ∈ orthogonal ∧ dual = separableConjugateSum fFamily xStar) ∧
    ((∃ xStar : Fin n → ℝ,
        xStar ∈ orthogonal ∧
          xStar ∈ euclideanRelativeInterior_fin n
            (effectiveDomain (Set.univ : Set (Fin n → ℝ))
              (separableConjugateSum fFamily))) →
      ∃ x : Fin n → ℝ, x ∈ (L : Set (Fin n → ℝ)) ∧ primal = f x) ∧
    (∀ x xStar : Fin n → ℝ,
      (x ∈ (L : Set (Fin n → ℝ)) ∧
        xStar ∈ orthogonal ∧
        f x = primal ∧
        primal = -dual ∧
        dual = separableConjugateSum fFamily xStar) ↔
          SeparableSubspaceKuhnTucker fFamily L x xStar))

/-- Lemma 31.4.5 (Separable Case of Corollary 31.4.2): let
`f : ℝ^n → ℝ ∪ {+∞}` be a separable closed proper convex function with
`f(x) = ∑ᵢ fᵢ(xᵢ)`, where each scalar coordinate function `fᵢ : ℝ → ℝ ∪ {+∞}` is closed proper
convex. Then `(1)` the conjugate `f⋆` is separable, namely
`f⋆(x⋆) = ∑ᵢ fᵢ⋆(x⋆ᵢ)`; `(2)` the primal-dual extremal problems in Corollary 31.4.2 reduce to
minimizing `∑ᵢ fᵢ(xᵢ)` on `L` and minimizing `∑ᵢ fᵢ⋆(x⋆ᵢ)` on `L⊥`; and `(3)` the
Kuhn-Tucker conditions reduce to membership of `x` in `L`, membership of `x⋆` in `L⊥`, and the
coordinatewise graph conditions `(xᵢ, x⋆ᵢ) ∈ Γᵢ`, where `Γᵢ` is the graph of `∂ fᵢ`. -/
theorem fenchelDuality_separableSubspace {n : ℕ}
    (f : (Fin n → ℝ) → EReal)
    (fFamily : Fin n → ℝ → EReal)
    (hf_sep : f = separableSum fFamily)
    (hf_closed : ERealFunction.ClosedConvexFunction f)
    (hf_proper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (_hfFamily_closed : ∀ j : Fin n, ERealFunction.ClosedConvexFunction (scalarCoordinateLift (fFamily j)))
    (hfFamily_proper :
      ∀ j : Fin n,
        ProperConvexFunctionOn (Set.univ : Set (Fin 1 → ℝ)) (scalarCoordinateLift (fFamily j)))
    (L : Submodule ℝ (Fin n → ℝ)) :
    SubspaceFenchelDuality f L ∧
      (∀ xStar : Fin n → ℝ,
        fenchelConjugate f xStar = separableConjugateSum fFamily xStar) ∧
      SeparableSubspaceFenchelDuality fFamily L := by
  subst f
  have hconj := fenchelConjugate_separableSum fFamily hfFamily_proper
  have hsubspace := fenchelDuality_subspace (separableSum fFamily)
    hf_proper hf_closed L
  refine ⟨hsubspace, hconj, ?_⟩
  have hconj_fun : fenchelConjugate (separableSum fFamily) =
      separableConjugateSum fFamily := funext hconj
  unfold SubspaceFenchelDuality at hsubspace
  unfold SeparableSubspaceFenchelDuality
  rw [hconj_fun] at hsubspace
  obtain ⟨hstrong, hprimal, hdual, hopt⟩ := hsubspace
  refine ⟨hstrong, hprimal, hdual, fun x xStar ↦ (hopt x xStar).trans ?_⟩
  have hsubgrad := euclideanSubgradient_separableSum_iff fFamily hf_proper hfFamily_proper x xStar
  constructor
  · rintro ⟨hsg, hx, hxStar⟩
    exact ⟨hx, hxStar, hsubgrad.mp hsg⟩
  · rintro ⟨hx, hxStar, hcoord⟩
    exact ⟨hsubgrad.mpr hcoord, hx, hxStar⟩

end ERealConvex
