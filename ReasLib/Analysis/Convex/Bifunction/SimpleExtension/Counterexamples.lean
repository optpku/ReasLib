/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.Domain
public import ReasLib.Analysis.Convex.Bifunction.PowerSaddle
public import ReasLib.Analysis.Convex.Bifunction.SimpleExtension.Domain
public import ReasLib.Analysis.Convex.Bifunction.SaddleEquivalence

/-!
# Counterexamples for simple extensions of saddle functions

The power kernel on the open unit square is finite and concave in its first variable
and convex in its second. Its lower and upper simple extensions are proper and retain the
two open unit intervals as coordinate domains and their product as effective domain.

The upper simple extension fails to be a saddle function in either orientation on the
whole product space. It also fails the joint requirements for saddle equivalence with
the lower extension, since that equivalence requires global concave-convexity of the
upper extension.
-/

@[expose] public section

namespace Bifunction

/-- The unrestricted assertion that both simple extensions of a finite saddle kernel on
nonempty convex coordinate sets are globally saddle, have the specified coordinate and
product domains, and are proper. -/
def UnrestrictedSimpleExtensionSaddleClaim : Prop :=
  ∀ {m n : ℕ} {C : Set (Fin m → ℝ)} {D : Set (Fin n → ℝ)},
    Convex ℝ C → Convex ℝ D → C.Nonempty → D.Nonempty →
    ∀ J : (Fin m → ℝ) → (Fin n → ℝ) → EReal,
      IsSaddleFunctionOn C D J →
      (∀ u ∈ C, ∀ v ∈ D, (⊥ : EReal) < J u v ∧ J u v < (⊤ : EReal)) →
      IsSaddleFunctionOn (Set.univ : Set (Fin m → ℝ)) (Set.univ : Set (Fin n → ℝ))
          (lowerSimpleExtension C D J) ∧
        saddleFirstDomain (lowerSimpleExtension C D J) = C ∧
        saddleSecondDomain (lowerSimpleExtension C D J) = D ∧
        saddleEffectiveDomain (lowerSimpleExtension C D J) = C ×ˢ D ∧
        IsProperSaddleFunction (lowerSimpleExtension C D J) ∧
        IsSaddleFunctionOn (Set.univ : Set (Fin m → ℝ)) (Set.univ : Set (Fin n → ℝ))
          (upperSimpleExtension C D J) ∧
        saddleFirstDomain (upperSimpleExtension C D J) = C ∧
        saddleSecondDomain (upperSimpleExtension C D J) = D ∧
        saddleEffectiveDomain (upperSimpleExtension C D J) = C ×ˢ D ∧
        IsProperSaddleFunction (upperSimpleExtension C D J)

/-- Both open unit intervals are convex and nonempty, and their power kernel is a saddle
function with finite values on the product. -/
lemma powerKernel_satisfiesSimpleExtensionHypotheses :
    Convex ℝ {u : Fin 1 → ℝ | InOpenUnitInterval u} ∧
      Convex ℝ {v : Fin 1 → ℝ | InOpenUnitInterval v} ∧
      ({u : Fin 1 → ℝ | InOpenUnitInterval u} : Set (Fin 1 → ℝ)).Nonempty ∧
      ({v : Fin 1 → ℝ | InOpenUnitInterval v} : Set (Fin 1 → ℝ)).Nonempty ∧
      IsSaddleFunctionOn
        {u : Fin 1 → ℝ | InOpenUnitInterval u}
        {v : Fin 1 → ℝ | InOpenUnitInterval v}
        oneDimensionalPowerKernel ∧
      (∀ u ∈ ({u : Fin 1 → ℝ | InOpenUnitInterval u} : Set (Fin 1 → ℝ)),
        ∀ v ∈ ({v : Fin 1 → ℝ | InOpenUnitInterval v} : Set (Fin 1 → ℝ)),
          (⊥ : EReal) < oneDimensionalPowerKernel u v ∧
            oneDimensionalPowerKernel u v < (⊤ : EReal)) := by
  refine ⟨convex_openUnitInterval, convex_openUnitInterval, openUnitInterval_nonempty,
    openUnitInterval_nonempty, Or.inl oneDimensionalPowerKernel_isConcaveConvexOn, ?_⟩
  intro u _ v _
  simp [oneDimensionalPowerKernel]

/-- The conjunction of global saddle status, the specified domains, and properness for both
simple extensions fails for the open-square power kernel because its upper extension is
not globally saddle. -/
lemma simpleExtensionSaddleConclusion_powerKernel_false :
    ¬ (IsSaddleFunctionOn (Set.univ : Set (Fin 1 → ℝ)) (Set.univ : Set (Fin 1 → ℝ))
          (lowerSimpleExtension
            {u : Fin 1 → ℝ | InOpenUnitInterval u}
            {v : Fin 1 → ℝ | InOpenUnitInterval v}
            oneDimensionalPowerKernel) ∧
        saddleFirstDomain
            (lowerSimpleExtension
              {u : Fin 1 → ℝ | InOpenUnitInterval u}
              {v : Fin 1 → ℝ | InOpenUnitInterval v}
              oneDimensionalPowerKernel) =
          {u : Fin 1 → ℝ | InOpenUnitInterval u} ∧
        saddleSecondDomain
            (lowerSimpleExtension
              {u : Fin 1 → ℝ | InOpenUnitInterval u}
              {v : Fin 1 → ℝ | InOpenUnitInterval v}
              oneDimensionalPowerKernel) =
          {v : Fin 1 → ℝ | InOpenUnitInterval v} ∧
        saddleEffectiveDomain
            (lowerSimpleExtension
              {u : Fin 1 → ℝ | InOpenUnitInterval u}
              {v : Fin 1 → ℝ | InOpenUnitInterval v}
              oneDimensionalPowerKernel) =
          {u : Fin 1 → ℝ | InOpenUnitInterval u} ×ˢ
            {v : Fin 1 → ℝ | InOpenUnitInterval v} ∧
        IsProperSaddleFunction
          (lowerSimpleExtension
            {u : Fin 1 → ℝ | InOpenUnitInterval u}
            {v : Fin 1 → ℝ | InOpenUnitInterval v}
            oneDimensionalPowerKernel) ∧
        IsSaddleFunctionOn (Set.univ : Set (Fin 1 → ℝ)) (Set.univ : Set (Fin 1 → ℝ))
          (upperSimpleExtension
            {u : Fin 1 → ℝ | InOpenUnitInterval u}
            {v : Fin 1 → ℝ | InOpenUnitInterval v}
            oneDimensionalPowerKernel) ∧
        saddleFirstDomain
            (upperSimpleExtension
              {u : Fin 1 → ℝ | InOpenUnitInterval u}
              {v : Fin 1 → ℝ | InOpenUnitInterval v}
              oneDimensionalPowerKernel) =
          {u : Fin 1 → ℝ | InOpenUnitInterval u} ∧
        saddleSecondDomain
            (upperSimpleExtension
              {u : Fin 1 → ℝ | InOpenUnitInterval u}
              {v : Fin 1 → ℝ | InOpenUnitInterval v}
              oneDimensionalPowerKernel) =
          {v : Fin 1 → ℝ | InOpenUnitInterval v} ∧
        saddleEffectiveDomain
            (upperSimpleExtension
              {u : Fin 1 → ℝ | InOpenUnitInterval u}
              {v : Fin 1 → ℝ | InOpenUnitInterval v}
              oneDimensionalPowerKernel) =
          {u : Fin 1 → ℝ | InOpenUnitInterval u} ×ˢ
            {v : Fin 1 → ℝ | InOpenUnitInterval v} ∧
        IsProperSaddleFunction
          (upperSimpleExtension
            {u : Fin 1 → ℝ | InOpenUnitInterval u}
            {v : Fin 1 → ℝ | InOpenUnitInterval v}
            oneDimensionalPowerKernel)) := by
  intro hConclusion
  rcases hConclusion with ⟨_, _, _, _, _, hUpperSaddle, _, _, _, _⟩
  -- The specialized conclusion already contains the upper-extension saddle claim that fails.
  exact upperSimpleExtension_powerKernel_not_saddle hUpperSaddle

/-- The open-unit power kernel refutes the unrestricted saddle claim because its upper simple
extension fails to be globally saddle. -/
lemma not_unrestrictedSimpleExtensionSaddleClaim :
    ¬ UnrestrictedSimpleExtensionSaddleClaim := by
  intro hClaim
  rcases powerKernel_satisfiesSimpleExtensionHypotheses with
    ⟨hC, hD, hCne, hDne, hJ, hJfinite⟩
  have hConclusion := hClaim hC hD hCne hDne oneDimensionalPowerKernel hJ hJfinite
  exact simpleExtensionSaddleConclusion_powerKernel_false hConclusion

/-- There is a finite saddle kernel on a product of nonempty convex one-dimensional sets whose
upper simple extension is saddle in neither orientation on the full product. -/
theorem exists_upperSimpleExtension_not_saddle :
    ∃ (C D : Set (Fin 1 → ℝ)) (J : (Fin 1 → ℝ) → (Fin 1 → ℝ) → EReal),
      Convex ℝ C ∧
        Convex ℝ D ∧
        C.Nonempty ∧
        D.Nonempty ∧
        IsSaddleFunctionOn C D J ∧
        (∀ u ∈ C, ∀ v ∈ D, (⊥ : EReal) < J u v ∧ J u v < (⊤ : EReal)) ∧
        ¬ IsSaddleFunctionOn (Set.univ : Set (Fin 1 → ℝ)) (Set.univ : Set (Fin 1 → ℝ))
          (upperSimpleExtension C D J) := by
  rcases powerKernel_satisfiesSimpleExtensionHypotheses with
    ⟨hC, hD, hCne, hDne, hJ, hJfinite⟩
  exact ⟨
    {u : Fin 1 → ℝ | InOpenUnitInterval u},
    {v : Fin 1 → ℝ | InOpenUnitInterval v},
    oneDimensionalPowerKernel,
    hC, hD, hCne, hDne, hJ, hJfinite,
    upperSimpleExtension_powerKernel_not_saddle⟩

/-- Both simple extensions of the open-unit power kernel have the open unit intervals as their
coordinate domains, the open unit square as their saddle effective domain, and are proper. -/
lemma powerKernel_simpleExtensions_domains_and_proper :
    saddleFirstDomain
        (lowerSimpleExtension
          {u : Fin 1 → ℝ | InOpenUnitInterval u}
          {v : Fin 1 → ℝ | InOpenUnitInterval v}
          oneDimensionalPowerKernel) =
      {u : Fin 1 → ℝ | InOpenUnitInterval u} ∧
      saddleSecondDomain
          (lowerSimpleExtension
            {u : Fin 1 → ℝ | InOpenUnitInterval u}
            {v : Fin 1 → ℝ | InOpenUnitInterval v}
            oneDimensionalPowerKernel) =
        {v : Fin 1 → ℝ | InOpenUnitInterval v} ∧
      saddleEffectiveDomain
          (lowerSimpleExtension
            {u : Fin 1 → ℝ | InOpenUnitInterval u}
            {v : Fin 1 → ℝ | InOpenUnitInterval v}
            oneDimensionalPowerKernel) =
        {u : Fin 1 → ℝ | InOpenUnitInterval u} ×ˢ
          {v : Fin 1 → ℝ | InOpenUnitInterval v} ∧
      IsProperSaddleFunction
        (lowerSimpleExtension
          {u : Fin 1 → ℝ | InOpenUnitInterval u}
          {v : Fin 1 → ℝ | InOpenUnitInterval v}
          oneDimensionalPowerKernel) ∧
      saddleFirstDomain
          (upperSimpleExtension
            {u : Fin 1 → ℝ | InOpenUnitInterval u}
            {v : Fin 1 → ℝ | InOpenUnitInterval v}
            oneDimensionalPowerKernel) =
        {u : Fin 1 → ℝ | InOpenUnitInterval u} ∧
      saddleSecondDomain
          (upperSimpleExtension
            {u : Fin 1 → ℝ | InOpenUnitInterval u}
            {v : Fin 1 → ℝ | InOpenUnitInterval v}
            oneDimensionalPowerKernel) =
        {v : Fin 1 → ℝ | InOpenUnitInterval v} ∧
      saddleEffectiveDomain
          (upperSimpleExtension
            {u : Fin 1 → ℝ | InOpenUnitInterval u}
            {v : Fin 1 → ℝ | InOpenUnitInterval v}
            oneDimensionalPowerKernel) =
        {u : Fin 1 → ℝ | InOpenUnitInterval u} ×ˢ
          {v : Fin 1 → ℝ | InOpenUnitInterval v} ∧
      IsProperSaddleFunction
        (upperSimpleExtension
          {u : Fin 1 → ℝ | InOpenUnitInterval u}
          {v : Fin 1 → ℝ | InOpenUnitInterval v}
          oneDimensionalPowerKernel) := by
  rcases powerKernel_satisfiesSimpleExtensionHypotheses with
    ⟨_, _, hCne, hDne, _, hJfinite⟩
  exact simpleExtensions_saddleDomains_and_proper hCne hDne oneDimensionalPowerKernel hJfinite

/-- The unrestricted assertion that the two simple extensions of a finite concave-convex kernel
on a nonempty convex product are saddle equivalent. -/
def UnrestrictedSimpleExtensionEquivalenceClaim : Prop :=
  ∀ {m n : ℕ} {C : Set (Fin m → ℝ)} {D : Set (Fin n → ℝ)},
    Convex ℝ C → Convex ℝ D → C.Nonempty → D.Nonempty →
    ∀ J : (Fin m → ℝ) → (Fin n → ℝ) → EReal,
      IsConcaveConvexOn C D J →
      (∀ u ∈ C, ∀ v ∈ D, (⊥ : EReal) < J u v ∧ J u v < (⊤ : EReal)) →
      saddleEquivalent (lowerSimpleExtension C D J) (upperSimpleExtension C D J)

/-- The upper simple extension of the open-unit power kernel fails global concave-convexity. -/
private lemma upperSimpleExtension_powerKernel_not_concaveConvex :
    ¬ IsConcaveConvexOn Set.univ Set.univ
      (upperSimpleExtension
        {u : Fin 1 → ℝ | InOpenUnitInterval u}
        {v : Fin 1 → ℝ | InOpenUnitInterval v}
        oneDimensionalPowerKernel) := by
  intro hUpperCC
  exact
    upperSimpleExtension_powerKernel_not_saddle (Or.inl hUpperCC)

/-- The simple extensions of the open-unit power kernel are not saddle equivalent, since the
upper extension fails global concave-convexity. -/
lemma powerKernel_simpleExtensions_not_saddleEquivalent :
    ¬ saddleEquivalent
      (lowerSimpleExtension
        {u : Fin 1 → ℝ | InOpenUnitInterval u}
        {v : Fin 1 → ℝ | InOpenUnitInterval v}
        oneDimensionalPowerKernel)
      (upperSimpleExtension
        {u : Fin 1 → ℝ | InOpenUnitInterval u}
        {v : Fin 1 → ℝ | InOpenUnitInterval v}
        oneDimensionalPowerKernel) := by
  intro hEq
  have hUpperCC :
      IsConcaveConvexOn Set.univ Set.univ
        (upperSimpleExtension
          {u : Fin 1 → ℝ | InOpenUnitInterval u}
          {v : Fin 1 → ℝ | InOpenUnitInterval v}
          oneDimensionalPowerKernel) := by
    exact saddleEquivalent_right_isConcaveConvex hEq
  exact upperSimpleExtension_powerKernel_not_concaveConvex hUpperCC

/-- The unrestricted equivalence claim implies saddle equivalence of the simple extensions of
the open-unit power kernel. -/
private lemma powerKernel_saddleEquivalent_of_unrestrictedClaim
    (hClaim : UnrestrictedSimpleExtensionEquivalenceClaim) :
    saddleEquivalent
      (lowerSimpleExtension
        {u : Fin 1 → ℝ | InOpenUnitInterval u}
        {v : Fin 1 → ℝ | InOpenUnitInterval v}
        oneDimensionalPowerKernel)
      (upperSimpleExtension
        {u : Fin 1 → ℝ | InOpenUnitInterval u}
        {v : Fin 1 → ℝ | InOpenUnitInterval v}
        oneDimensionalPowerKernel) := by
  rcases powerKernel_satisfiesSimpleExtensionHypotheses with
    ⟨hC, hD, hCne, hDne, _hJ, hJfinite⟩
  exact
    hClaim hC hD hCne hDne oneDimensionalPowerKernel
      oneDimensionalPowerKernel_isConcaveConvexOn
      hJfinite

/-- The unrestricted equivalence claim implies global concave-convexity of the upper simple
extension of the open-unit power kernel. -/
private lemma powerKernel_upperConcaveConvex_of_unrestrictedClaim
    (hClaim : UnrestrictedSimpleExtensionEquivalenceClaim) :
    IsConcaveConvexOn Set.univ Set.univ
      (upperSimpleExtension
        {u : Fin 1 → ℝ | InOpenUnitInterval u}
        {v : Fin 1 → ℝ | InOpenUnitInterval v}
        oneDimensionalPowerKernel) := by
  have hEq :
      saddleEquivalent
        (lowerSimpleExtension
          {u : Fin 1 → ℝ | InOpenUnitInterval u}
          {v : Fin 1 → ℝ | InOpenUnitInterval v}
          oneDimensionalPowerKernel)
        (upperSimpleExtension
          {u : Fin 1 → ℝ | InOpenUnitInterval u}
          {v : Fin 1 → ℝ | InOpenUnitInterval v}
          oneDimensionalPowerKernel) := by
    exact powerKernel_saddleEquivalent_of_unrestrictedClaim hClaim
  exact saddleEquivalent_right_isConcaveConvex hEq

/-- The open-unit power kernel refutes the unrestricted saddle-equivalence claim for simple
extensions. -/
theorem not_unrestrictedSimpleExtensionEquivalenceClaim :
    ¬ UnrestrictedSimpleExtensionEquivalenceClaim :=
  fun hClaim => powerKernel_simpleExtensions_not_saddleEquivalent
    (powerKernel_saddleEquivalent_of_unrestrictedClaim hClaim)

/-- There is a finite concave-convex kernel on a product of nonempty convex one-dimensional sets
whose two simple extensions are not saddle equivalent. -/
theorem exists_simpleExtensions_not_saddleEquivalent :
    ∃ (C D : Set (Fin 1 → ℝ)) (J : (Fin 1 → ℝ) → (Fin 1 → ℝ) → EReal),
      Convex ℝ C ∧
        Convex ℝ D ∧
        C.Nonempty ∧
        D.Nonempty ∧
        IsConcaveConvexOn C D J ∧
        (∀ u ∈ C, ∀ v ∈ D, (⊥ : EReal) < J u v ∧ J u v < (⊤ : EReal)) ∧
        ¬ saddleEquivalent (lowerSimpleExtension C D J) (upperSimpleExtension C D J) := by
  rcases powerKernel_satisfiesSimpleExtensionHypotheses with
    ⟨hC, hD, hCne, hDne, _hJ, hJfinite⟩
  exact ⟨
    {u : Fin 1 → ℝ | InOpenUnitInterval u},
    {v : Fin 1 → ℝ | InOpenUnitInterval v},
    oneDimensionalPowerKernel,
    hC, hD, hCne, hDne,
    oneDimensionalPowerKernel_isConcaveConvexOn,
    hJfinite,
    powerKernel_simpleExtensions_not_saddleEquivalent⟩

end Bifunction
