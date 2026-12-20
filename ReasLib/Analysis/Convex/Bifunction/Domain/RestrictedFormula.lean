/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.Domain

/-!
# Bifunction domains from restricted pairing formulas

A restricted infimum formula for the coordinate adjoint implies
that its domain lies in the dual restriction set, because every
adjoint section outside that set is constantly negative infinity.
On the primal side, a Fenchel pairing kernel with a prescribed
domain of slices having a value above negative infinity upgrades
an existing primal-domain inclusion to equality.
-/

@[expose] public section

open scoped Matrix

open scoped Classical in
/-- The restricted dual infimum formula forces the adjoint domain to lie in `D`, since
every adjoint section outside `D` is constantly bottom. -/
theorem Bifunction.adjointDom_subset_of_restrictedDualFormula
    {m n : ℕ}
    {C : Set (Fin m → ℝ)}
    {D : Set (Fin n → ℝ)}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hF :
      ∀ (xStar : Fin n → ℝ) (uStar : Fin m → ℝ),
        Bifunction.adjointCoord F xStar uStar =
          if xStar ∈ D then
            sInf (Set.range fun u : C => ↑(↑u ⬝ᵥ uStar - K (↑u) xStar))
          else ⊥) :
    Bifunction.adjointDom F ⊆ D := by
  classical
  intro xStar hxDom
  -- Step 1: a point outside `D` makes the whole genuine adjoint section identically `⊥`,
  -- so it cannot belong to the adjoint domain.
  by_contra hxNot
  rcases hxDom with ⟨uStar, huStar⟩
  have hValue : Bifunction.adjointCoord F xStar uStar = ⊥ := by
    simpa [hxNot] using hF xStar uStar
  exact huStar hValue

/-- If the Fenchel pairing is represented by a kernel whose non-bottom slices occur exactly on
`C`, the inclusion of the primal domain in `C` is an equality. -/
theorem Bifunction.primalDom_eq_of_pairing_nonbotDomain
    {m n : ℕ}
    {C : Set (Fin m → ℝ)}
    {K1 : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hSliceDomain : {u : Fin m → ℝ | ∃ xStar : Fin n → ℝ, K1 u xStar ≠ ⊥} = C)
    (hParameterDomainSubset : Bifunction.primalDom F ⊆ C)
    (hPrimalPairing :
      ∀ (u : Fin m → ℝ) (xStar : Fin n → ℝ),
        K1 u xStar = ERealConvex.fenchelConjugate (F u) xStar) :
    Bifunction.primalDom F = C := by
  classical
  apply Set.Subset.antisymm
  · exact hParameterDomainSubset
  · intro u hu
    -- Step 1: use the exact non-`⊥` slice description of `K1` to choose a dual witness at
    -- which the primal kernel does not collapse to `⊥`.
    have huSlice : u ∈ {u : Fin m → ℝ | ∃ xStar : Fin n → ℝ, K1 u xStar ≠ ⊥} := by
      simpa [hSliceDomain] using hu
    rcases huSlice with ⟨xStar, hxStar⟩
    -- Step 2: if `u` lay outside `dom F`, the standard off-domain pairing collapse would
    -- force the same `K1` value to be `⊥`, contradicting the chosen slice witness.
    by_contra huOut
    have hPairBot :
        ERealConvex.fenchelConjugate (F u) xStar = ⊥ :=
      (Bifunction.primalCollapse_off_domain (F := F) huOut).2 xStar
    have hK1Bot : K1 u xStar = ⊥ := by
      rw [hPrimalPairing u xStar, hPairBot]
    exact hxStar hK1Bot
