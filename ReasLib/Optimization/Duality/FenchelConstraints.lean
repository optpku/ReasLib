/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.AffineSpace.Hyperplane
public import ReasLib.Analysis.Convex.ExtendedIndicator
public import ReasLib.Optimization.Duality.FenchelCone
import Mathlib.Tactic.Linarith

/-!
# Fenchel duality for orthant and subspace constraints

For a closed proper convex function on a finite-dimensional coordinate space,
the primal problem minimizes the function over the nonnegative orthant or
over a linear subspace. The dual problem minimizes the Fenchel conjugate over
the same orthant or over the orthogonal complement of the subspace,
respectively.

If either feasible set meets the relative interior of its objective's
effective domain, the two infima are negatives of each other and the opposite
problem attains its infimum. A feasible pair is optimal with zero duality gap
exactly when the dual vector is a subgradient at the primal point and the
pair satisfies complementarity. In the orthant this means that every
coordinate product is zero. In the subspace case orthogonality supplies
complementarity directly.
-/

@[expose] public section

namespace ERealConvex

/-- Fenchel duality, cross-attainment, and coordinatewise complementarity for the
nonnegative orthant. -/
def OrthantFenchelDuality {n : ℕ} (f : (Fin n → ℝ) → EReal) : Prop :=
  let K := ConvexCone.positive ℝ (Fin n → ℝ)
  let primal := ERealConvex.conePrimalInfimum f K
  let dual := ERealConvex.coneDualInfimum (n := n) f K
  (((∃ x : Fin n → ℝ,
        x ∈ euclideanRelativeInterior_fin n
          (effectiveDomain (Set.univ : Set (Fin n → ℝ)) f) ∧
        0 ≤ x) ∨
      ∃ xStar : Fin n → ℝ,
        xStar ∈ euclideanRelativeInterior_fin n
          (effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fenchelConjugate f)) ∧
        0 ≤ xStar) →
    primal = -dual) ∧
  ((∃ x : Fin n → ℝ,
      x ∈ euclideanRelativeInterior_fin n
        (effectiveDomain (Set.univ : Set (Fin n → ℝ)) f) ∧
      0 ≤ x) →
    ∃ xStar : Fin n → ℝ, 0 ≤ xStar ∧ dual = fenchelConjugate f xStar) ∧
  ((∃ xStar : Fin n → ℝ,
      xStar ∈ euclideanRelativeInterior_fin n
        (effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fenchelConjugate f)) ∧
      0 ≤ xStar) →
    ∃ x : Fin n → ℝ, 0 ≤ x ∧ primal = f x) ∧
  (∀ x xStar : Fin n → ℝ,
    (f x = primal ∧
      primal = -dual ∧
      dual = fenchelConjugate f xStar ∧
      0 ≤ x ∧
      0 ≤ xStar) ↔
        dotProductEquiv ℝ (Fin n) xStar ∈ subgradientInequalitySet f x ∧
          0 ≤ x ∧
          0 ≤ xStar ∧
          ∀ j : Fin n, x j * xStar j = 0)

/-- Fenchel duality, cross-attainment, and optimality on a subspace and its
orthogonal complement. -/
def SubspaceFenchelDuality {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (L : Submodule ℝ (Fin n → ℝ)) : Prop :=
  let orthogonal : Set (Fin n → ℝ) :=
    orthogonalComplement n L
  let primal : EReal :=
    ⨅ x, f x + extendedIndicator (L : Set (Fin n → ℝ)) x
  let dual : EReal :=
    ⨅ xStar, fenchelConjugate f xStar + extendedIndicator orthogonal xStar
  ((((∃ x : Fin n → ℝ,
          x ∈ (L : Set (Fin n → ℝ)) ∧
            x ∈ euclideanRelativeInterior_fin n
              (effectiveDomain (Set.univ : Set (Fin n → ℝ)) f)) ∨
        ∃ xStar : Fin n → ℝ,
          xStar ∈ orthogonal ∧
            xStar ∈ euclideanRelativeInterior_fin n
              (effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fenchelConjugate f))) →
      primal = -dual) ∧
    ((∃ x : Fin n → ℝ,
        x ∈ (L : Set (Fin n → ℝ)) ∧
          x ∈ euclideanRelativeInterior_fin n
            (effectiveDomain (Set.univ : Set (Fin n → ℝ)) f)) →
      ∃ xStar : Fin n → ℝ, xStar ∈ orthogonal ∧ dual = fenchelConjugate f xStar) ∧
    ((∃ xStar : Fin n → ℝ,
        xStar ∈ orthogonal ∧
          xStar ∈ euclideanRelativeInterior_fin n
            (effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fenchelConjugate f))) →
      ∃ x : Fin n → ℝ, x ∈ (L : Set (Fin n → ℝ)) ∧ primal = f x) ∧
    (∀ x xStar : Fin n → ℝ,
      (x ∈ (L : Set (Fin n → ℝ)) ∧
        xStar ∈ orthogonal ∧
        f x = primal ∧
        primal = -dual ∧
        dual = fenchelConjugate f xStar) ↔
          dotProductEquiv ℝ (Fin n) xStar ∈ subgradientInequalitySet f x ∧
            x ∈ (L : Set (Fin n → ℝ)) ∧
            xStar ∈ orthogonal))

private theorem dotProduct_eq_zero_iff_coordinatewise {n : ℕ}
    {x xStar : Fin n → ℝ}
    (hx : 0 ≤ x) (hxStar : 0 ≤ xStar) :
    dotProduct x xStar = 0 ↔ ∀ j : Fin n, x j * xStar j = 0 := by
  constructor
  · intro hdot j
    -- A sum of nonnegative coordinate products can vanish only when each term vanishes.
    have hterms_nonneg : ∀ i ∈ Finset.univ, 0 ≤ x i * xStar i := by
      intro i hi
      exact mul_nonneg (hx i) (hxStar i)
    have hzero_sum : ∑ i, x i * xStar i = 0 := by
      simpa [dotProduct] using hdot
    exact (Finset.sum_eq_zero_iff_of_nonneg hterms_nonneg).1 hzero_sum j (by simp)
  · intro hcoord
    -- Coordinatewise complementarity makes every summand in the dot product vanish.
    simp [dotProduct, hcoord]

private theorem mem_dualSubmodule_iff {n : ℕ}
    (L : Submodule ℝ (Fin n → ℝ)) {xStar : Fin n → ℝ} :
    xStar ∈ ERealConvex.coneDualFeasibleSet L.toConvexCone ↔
      xStar ∈ orthogonalComplement n L := by
  constructor
  · intro hxStar
    change ∀ x ∈ L, dotProduct xStar x = 0
    intro x hx
    -- Dual feasibility applied to `x` and `-x` forces the pairing to vanish.
    have hnonneg : 0 ≤ dotProduct x xStar :=
      ERealConvex.mem_coneDualFeasibleSet_iff.mp hxStar x (by simpa using hx)
    have hneg_nonneg : 0 ≤ dotProduct (-x) xStar := by
      exact ERealConvex.mem_coneDualFeasibleSet_iff.mp hxStar (-x) (by simpa using L.neg_mem hx)
    have hnonpos : dotProduct x xStar ≤ 0 := by
      have : 0 ≤ -(dotProduct x xStar) := by
        simpa using hneg_nonneg
      linarith
    have hzero : dotProduct x xStar = 0 := le_antisymm hnonpos hnonneg
    simpa [dotProduct_comm] using hzero
  · intro hxStar
    apply ERealConvex.mem_coneDualFeasibleSet_iff.mpr
    intro x hx
    -- Orthogonality immediately gives the nonnegative inequality required by the dual cone.
    change ∀ y ∈ L, dotProduct xStar y = 0 at hxStar
    rw [dotProduct_comm, hxStar x hx]

/-- The nonnegative orthant satisfies Fenchel duality with coordinatewise complementarity. -/
theorem fenchelDuality_orthant {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (hf : ProperConvexFunctionOn Set.univ f) (hclosed : ERealFunction.ClosedConvexFunction f) :
    OrthantFenchelDuality f := by
  let K := ConvexCone.positive ℝ (Fin n → ℝ)
  have hK : (K : Set (Fin n → ℝ)) = Set.Ici 0 := rfl
  have hK_nonempty : (K : Set (Fin n → ℝ)).Nonempty := ⟨0, by rw [hK]; exact Set.mem_Ici.mpr (le_refl (0 : Fin n → ℝ))⟩
  have hK_closed : IsClosed (K : Set (Fin n → ℝ)) := hK.symm ▸ isClosed_Ici
  obtain ⟨_, _, hPoly, hOpt⟩ := cone_fenchel_duality f hf hclosed K hK_nonempty hK_closed
  obtain ⟨hA, hB⟩ := hPoly (isPolyhedralConstraintCone_positive (n := n))
  have hA' (h : ∃ x, x ∈ euclideanRelativeInterior_fin n (effectiveDomain Set.univ f) ∧ 0 ≤ x) :=
    hA h
  have hB' (h : ∃ p, p ∈ euclideanRelativeInterior_fin n
      (effectiveDomain Set.univ (fenchelConjugate f)) ∧ 0 ≤ p) :=
    hB (by
      obtain ⟨p, hri, hp⟩ := h
      exact ⟨p, hri, mem_coneDualFeasibleSet_positive_iff.mpr hp⟩)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (ha | hb)
    · exact (hA' ha).1
    · exact (hB' hb).1
  · intro ha
    obtain ⟨p, hp, heq⟩ := (hA' ha).2
    exact ⟨p, mem_coneDualFeasibleSet_positive_iff.mp hp, heq⟩
  · intro hb
    exact (hB' hb).2
  · intro x p
    constructor
    · rintro ⟨hfx, hgap, hfp, hx, hp⟩
      obtain ⟨hsub, _, _, hdot⟩ := (hOpt x p).mp
        ⟨hx, mem_coneDualFeasibleSet_positive_iff.mpr hp, hfx, hgap, hfp⟩
      exact ⟨hsub, hx, hp, (dotProduct_eq_zero_iff_coordinatewise hx hp).mp hdot⟩
    · rintro ⟨hsub, hx, hp, hcoord⟩
      obtain ⟨_, _, hfx, hgap, hfp⟩ := (hOpt x p).mpr
        ⟨hsub, hx, mem_coneDualFeasibleSet_positive_iff.mpr hp,
          (dotProduct_eq_zero_iff_coordinatewise hx hp).mpr hcoord⟩
      exact ⟨hfx, hgap, hfp, hx, hp⟩

/-- A subspace and its orthogonal complement satisfy Fenchel duality. -/
theorem fenchelDuality_subspace {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (hf : ProperConvexFunctionOn Set.univ f) (hclosed : ERealFunction.ClosedConvexFunction f)
    (L : Submodule ℝ (Fin n → ℝ)) : SubspaceFenchelDuality f L := by
  let K := L.toConvexCone
  let orthogonal : Set (Fin n → ℝ) := orthogonalComplement n L
  have hK_nonempty : (K : Set (Fin n → ℝ)).Nonempty := ⟨0, L.zero_mem⟩
  have hK_closed : IsClosed (K : Set (Fin n → ℝ)) := L.closed_of_finiteDimensional
  have hOrth : coneDualFeasibleSet K = orthogonal := Set.ext (fun _ ↦ mem_dualSubmodule_iff L)
  have ri_eq (S : Submodule ℝ (Fin n → ℝ)) :
      euclideanRelativeInterior_fin n (S : Set (Fin n → ℝ)) = S := by
    rw [euclideanRelativeInterior_fin_eq_intrinsicInterior, intrinsicInterior_coordinateSubmodule_eq]
  obtain ⟨hA, hB, _, hOpt⟩ := cone_fenchel_duality f hf hclosed K hK_nonempty hK_closed
  have hA' (h : ∃ x ∈ L, x ∈ euclideanRelativeInterior_fin n (effectiveDomain Set.univ f)) :=
    hA (by
      obtain ⟨x, hx, hri⟩ := h
      exact ⟨x, hri, by change x ∈ euclideanRelativeInterior_fin n (L : Set _)
                        rw [ri_eq L]; exact hx⟩)
  have hB' (h : ∃ p ∈ orthogonal, p ∈ euclideanRelativeInterior_fin n
      (effectiveDomain Set.univ (fenchelConjugate f))) :=
    hB (by
      obtain ⟨p, hp, hri⟩ := h
      refine ⟨p, hri, ?_⟩
      rw [hOrth]
      change p ∈ euclideanRelativeInterior_fin n (orthogonalComplement n L : Set _)
      rw [ri_eq (orthogonalComplement n L)]
      exact hp)
  simp only [conePrimalInfimum, coneDualInfimum, hOrth] at hA' hB' hOpt
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (ha | hb)
    · exact (hA' ha).1
    · exact (hB' hb).1
  · intro ha
    exact (hA' ha).2
  · intro hb
    exact (hB' hb).2
  · intro x p
    constructor
    · intro h
      obtain ⟨hsub, hx, hp, _⟩ := (hOpt x p).mp h
      exact ⟨hsub, hx, hp⟩
    · rintro ⟨hsub, hx, hp⟩
      have hpair : dotProduct p x = 0 := hp x hx
      exact (hOpt x p).mpr ⟨hsub, hx, hp, (dotProduct_comm x p).trans hpair⟩

end ERealConvex
