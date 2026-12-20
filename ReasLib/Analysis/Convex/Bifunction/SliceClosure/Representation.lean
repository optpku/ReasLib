/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.ImageClosed
public import ReasLib.Analysis.Convex.Bifunction.Domain
public import ReasLib.Analysis.Convex.Bifunction.SaddleFunction
public import ReasLib.Analysis.Convex.Bifunction.SliceClosure.Constant
public import ReasLib.Analysis.Convex.Bifunction.SliceClosure.Realization
import Mathlib.Tactic.Linarith

/-!
# Representation of mixed slice closures

For a concave-convex kernel, the mixed closures apply concave closure in the
first variable and convex closure in the second, in the two possible orders.
Under ordering, concavity-convexity, slice closedness, and finiteness hypotheses,
a graph-closed convex realization without `-∞` values and injectivity of the
primal pairing give a unique image-closed convex bifunction. Its sectionwise
Fenchel pairing gives the lower closure, and its iterated convex pairing gives
the upper closure.

The constant `+∞` kernel in dimension zero is improper and refutes the
unrestricted representation statement.
-/

@[expose] public section

open scoped Matrix

namespace Bifunction

variable {m n : ℕ}

private lemma constTop_zero_isConcaveConvex :
    IsConcaveConvexOn Set.univ Set.univ
      ((fun (_ : Fin 0 → ℝ) (_ : Fin 0 → ℝ) => (⊤ : EReal)) : (Fin 0 → ℝ) → (Fin 0 → ℝ) → EReal) := by
  unfold IsConcaveConvexOn
  constructor
  · intro v hv x y hx hy a b ha hb hab hxy
    have hx0 : x = (0 : Fin 0 → ℝ) := Subsingleton.elim _ _
    have hy0 : y = (0 : Fin 0 → ℝ) := Subsingleton.elim _ _
    rw [hx0, hy0]
    simp
  · intro u hu x y hx hy a b ha hb hab hxy
    have hx0 : x = (0 : Fin 0 → ℝ) := Subsingleton.elim _ _
    have hy0 : y = (0 : Fin 0 → ℝ) := Subsingleton.elim _ _
    rw [hx0, hy0]
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by
        linarith
      rw [ha0, hb1]
      simp
    · have haPos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      rw [EReal.coe_mul_top_of_pos haPos]
      by_cases hb0 : b = 0
      · rw [hb0]
        simp
      · have hbPos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
        rw [EReal.coe_mul_top_of_pos hbPos]
        change (⊤ : EReal) ≤ ⊤ + ⊤
        rw [EReal.top_add_top]

private lemma constTop_zero_lowerClosure_eq_self
    (_h : IsConcaveConvexOn Set.univ Set.univ
      (fun (_ : Fin 0 → ℝ) (_ : Fin 0 → ℝ) => (⊤ : EReal))) :
    convexClosureInSecond
        (concaveClosureInFirst (fun (_ : Fin 0 → ℝ) (_ : Fin 0 → ℝ) => (⊤ : EReal))) =
      (fun (_ : Fin 0 → ℝ) (_ : Fin 0 → ℝ) => (⊤ : EReal)) := by
  rw [concaveClosureInFirst_const, convexClosureInSecond_const]

private lemma constTop_zero_lowerClosure_at_origin :
    let K : ((Fin 0 → ℝ) → (Fin 0 → ℝ) → EReal) := fun _ _ => (⊤ : EReal)
    let hK : IsConcaveConvexOn Set.univ Set.univ K := constTop_zero_isConcaveConvex
    convexClosureInSecond (concaveClosureInFirst K) 0 0 = (⊤ : EReal) := by
  intro K hK
  exact congrFun (congrFun (constTop_zero_lowerClosure_eq_self hK) 0) 0

private lemma constTop_zero_lowerClosure_not_finite :
    let K : ((Fin 0 → ℝ) → (Fin 0 → ℝ) → EReal) := fun _ _ => (⊤ : EReal)
    let hK : IsConcaveConvexOn Set.univ Set.univ K := constTop_zero_isConcaveConvex
    ¬ ((∀ u x, convexClosureInSecond (concaveClosureInFirst K) u x ≠ ⊥) ∧
      ∀ u x, convexClosureInSecond (concaveClosureInFirst K) u x ≠ ⊤) := by
  intro K hK hFinite
  exact hFinite.2 0 0 constTop_zero_lowerClosure_at_origin

private lemma exists_nonfinite_lowerClosure :
    ∃ (m n : ℕ) (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) (h : IsConcaveConvexOn Set.univ Set.univ K),
      ¬ ((∀ u x, convexClosureInSecond (concaveClosureInFirst K) u x ≠ ⊥) ∧
      ∀ u x, convexClosureInSecond (concaveClosureInFirst K) u x ≠ ⊤) := by
  let K : ((Fin 0 → ℝ) → (Fin 0 → ℝ) → EReal) := fun _ _ => (⊤ : EReal)
  let hK : IsConcaveConvexOn Set.univ Set.univ K :=
    constTop_zero_isConcaveConvex
  refine ⟨0, 0, K, hK, ?_⟩
  simpa [K, hK] using
    (constTop_zero_lowerClosure_not_finite)

private lemma constTop_zero_saddleDomain_empty :
    let K : ((Fin 0 → ℝ) → (Fin 0 → ℝ) → EReal) := fun _ _ => (⊤ : EReal)
    saddleEffectiveDomain K = (∅ : Set ((Fin 0 → ℝ) × (Fin 0 → ℝ))) := by
  intro K
  ext p
  simp [saddleEffectiveDomain, saddleFirstDomain, saddleSecondDomain, K]

private lemma constTop_zero_not_proper :
    let K : ((Fin 0 → ℝ) → (Fin 0 → ℝ) → EReal) := fun _ _ => (⊤ : EReal)
    ¬ IsProperSaddleFunction K := by
  intro K hProper
  rw [IsProperSaddleFunction,
    constTop_zero_saddleDomain_empty] at hProper
  exact hProper rfl

private lemma false_of_imageClosed_pairing_zero_eq_top
    {F : (Fin 0 → ℝ) → (Fin 0 → ℝ) → EReal}
    (hF : IsClosedConvexBifunction F)
    (hPair : convexBifunctionClosedKernel F 0 0 = (⊤ : EReal)) :
    False := by
  have hSingleton : convexBifunctionClosedKernel F 0 0 = -F 0 0 := by
    unfold convexBifunctionClosedKernel ERealConvex.fenchelConjugate
    rw [sSup_range]
    apply le_antisymm
    · apply iSup_le
      intro x
      have hx : x = (0 : Fin 0 → ℝ) := Subsingleton.elim _ _
      simp [hx]
    · simpa using
        (le_iSup (fun x : Fin 0 → ℝ => (↑(x ⬝ᵥ (0 : Fin 0 → ℝ)) : EReal) - F 0 x) 0)
  rw [hSingleton, EReal.neg_eq_top_iff] at hPair
  exact hF.2.1 0 0 hPair

private lemma pairing_zero_eq_top_of_constTop_lowerClosure
    {F : (Fin 0 → ℝ) → (Fin 0 → ℝ) → EReal}
    (hLower : convexClosureInSecond
        (concaveClosureInFirst (fun (_ : Fin 0 → ℝ) (_ : Fin 0 → ℝ) => (⊤ : EReal))) =
      convexBifunctionClosedKernel F) :
    convexBifunctionClosedKernel F 0 0 = ⊤ := by
  rw [← hLower]
  exact constTop_zero_lowerClosure_at_origin

private lemma constTop_zero_no_representation :
    let K : ((Fin 0 → ℝ) → (Fin 0 → ℝ) → EReal) := fun _ _ => (⊤ : EReal)
    let hK : IsConcaveConvexOn Set.univ Set.univ K := constTop_zero_isConcaveConvex
    ¬ ∃ F : (Fin 0 → ℝ) → (Fin 0 → ℝ) → EReal,
        IsClosedConvexBifunction F ∧
          convexClosureInSecond (concaveClosureInFirst K) = convexBifunctionClosedKernel F ∧
          concaveClosureInFirst (convexClosureInSecond K) = iteratedConvexPairing F := by
  intro K hK hExists
  rcases hExists with ⟨F, hF, hLower, _⟩
  exact false_of_imageClosed_pairing_zero_eq_top hF
    (pairing_zero_eq_top_of_constTop_lowerClosure hLower)

private lemma constTop_zero_no_unique_representation :
    let K : ((Fin 0 → ℝ) → (Fin 0 → ℝ) → EReal) := fun _ _ => (⊤ : EReal)
    let hK : IsConcaveConvexOn Set.univ Set.univ K := constTop_zero_isConcaveConvex
    ¬ ∃! F : (Fin 0 → ℝ) → (Fin 0 → ℝ) → EReal,
      IsClosedConvexBifunction F ∧
        convexClosureInSecond (concaveClosureInFirst K) = convexBifunctionClosedKernel F ∧
        concaveClosureInFirst (convexClosureInSecond K) = iteratedConvexPairing F := by
  intro K hK hExists
  have hNoWitness :
      ¬ ∃ F : (Fin 0 → ℝ) → (Fin 0 → ℝ) → EReal,
          IsClosedConvexBifunction F ∧
            convexClosureInSecond (concaveClosureInFirst K) = convexBifunctionClosedKernel F ∧
            concaveClosureInFirst (convexClosureInSecond K) = iteratedConvexPairing F := by
    simpa [K, hK] using constTop_zero_no_representation
  exact hNoWitness hExists.exists

/-- There is an improper concave-convex kernel in dimension zero for which no unique
image-closed convex bifunction represents the mixed closures by the two convex pairings. -/
theorem exists_improper_zeroDimensional_kernel_without_representation :
    ∃ (K : (Fin 0 → ℝ) → (Fin 0 → ℝ) → EReal) (hK : IsConcaveConvexOn Set.univ Set.univ K),
      ¬ IsProperSaddleFunction K ∧
      ¬ ∃! F : (Fin 0 → ℝ) → (Fin 0 → ℝ) → EReal,
          IsClosedConvexBifunction F ∧
            convexClosureInSecond (concaveClosureInFirst K) = convexBifunctionClosedKernel F ∧
            concaveClosureInFirst (convexClosureInSecond K) = iteratedConvexPairing F := by
  let K : ((Fin 0 → ℝ) → (Fin 0 → ℝ) → EReal) := fun _ _ => (⊤ : EReal)
  let hK : IsConcaveConvexOn Set.univ Set.univ K :=
    constTop_zero_isConcaveConvex
  refine ⟨K, hK, ?_, ?_⟩
  · simpa [K] using constTop_zero_not_proper
  · simpa [K, hK] using constTop_zero_no_unique_representation

private lemma exists_kernel_without_unique_representation :
    ∃ (m n : ℕ) (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) (h : IsConcaveConvexOn Set.univ Set.univ K),
      ¬ ∃! F : (Fin m → ℝ) → (Fin n → ℝ) → EReal,
          IsClosedConvexBifunction F ∧
            convexClosureInSecond (concaveClosureInFirst K) = convexBifunctionClosedKernel F ∧
            concaveClosureInFirst (convexClosureInSecond K) = iteratedConvexPairing F := by
  rcases exists_improper_zeroDimensional_kernel_without_representation with
    ⟨K0, hK0, _hImproper, hNoWitness⟩
  exact ⟨0, 0, K0, hK0, hNoWitness⟩

private lemma false_of_unrestricted_representation_at
    {m n : ℕ} {K : ((Fin m → ℝ) → (Fin n → ℝ) → EReal)} (hK : IsConcaveConvexOn Set.univ Set.univ K)
    (hNoWitness :
      ¬ ∃! F : (Fin m → ℝ) → (Fin n → ℝ) → EReal,
          IsClosedConvexBifunction F ∧
            convexClosureInSecond (concaveClosureInFirst K) = convexBifunctionClosedKernel F ∧
            concaveClosureInFirst (convexClosureInSecond K) = iteratedConvexPairing F)
    (hScheme :
      ∀ {m n : ℕ} (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) (h : IsConcaveConvexOn Set.univ Set.univ K),
        ∃! F : (Fin m → ℝ) → (Fin n → ℝ) → EReal,
          IsClosedConvexBifunction F ∧
            convexClosureInSecond (concaveClosureInFirst K) = convexBifunctionClosedKernel F ∧
            concaveClosureInFirst (convexClosureInSecond K) = iteratedConvexPairing F) :
    False := by
  exact hNoWitness (hScheme K hK)

private lemma false_of_unrestricted_representation
    (hScheme :
      ∀ {m n : ℕ} (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) (h : IsConcaveConvexOn Set.univ Set.univ K),
        ∃! F : (Fin m → ℝ) → (Fin n → ℝ) → EReal,
          IsClosedConvexBifunction F ∧
            convexClosureInSecond (concaveClosureInFirst K) = convexBifunctionClosedKernel F ∧
            concaveClosureInFirst (convexClosureInSecond K) = iteratedConvexPairing F) :
    False := by
  rcases exists_kernel_without_unique_representation with
    ⟨m0, n0, K0, hK0, hNoWitness⟩
  exact false_of_unrestricted_representation_at hK0 hNoWitness hScheme

/-- The unrestricted scheme asks for a unique image-closed convex bifunction for every
concave-convex kernel in every pair of dimensions, representing the lower closure by
the sectionwise Fenchel pairing and the upper closure by the iterated convex pairing. -/
def UnrestrictedMixedClosureRepresentation : Prop :=
  ∀ {m n : ℕ} (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) (h : IsConcaveConvexOn Set.univ Set.univ K),
    ∃! F : (Fin m → ℝ) → (Fin n → ℝ) → EReal,
      IsClosedConvexBifunction F ∧
        convexClosureInSecond (concaveClosureInFirst K) = convexBifunctionClosedKernel F ∧
        concaveClosureInFirst (convexClosureInSecond K) = iteratedConvexPairing F

private lemma unrestricted_representation_at_constTop_zero
    (hScheme : UnrestrictedMixedClosureRepresentation) :
    let K : ((Fin 0 → ℝ) → (Fin 0 → ℝ) → EReal) := fun _ _ => (⊤ : EReal)
    let hK : IsConcaveConvexOn Set.univ Set.univ K := constTop_zero_isConcaveConvex
    ∃! F : (Fin 0 → ℝ) → (Fin 0 → ℝ) → EReal,
      IsClosedConvexBifunction F ∧
        convexClosureInSecond (concaveClosureInFirst K) = convexBifunctionClosedKernel F ∧
        concaveClosureInFirst (convexClosureInSecond K) = iteratedConvexPairing F := by
  intro K hK
  exact hScheme K hK

/-- The conditional representation scheme assumes ordered concave-convex mixed closures,
one-sided closedness, and a finite lower closure. It also assumes a graph-closed convex
realization without bottom values and injectivity of the primal pairing on image-closed
bifunctions. It asserts a unique image-closed realization of both closures. -/
def AdmissibleMixedClosureRepresentation : Prop :=
  ∀ {m n : ℕ} (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) (h : IsConcaveConvexOn Set.univ Set.univ K),
    convexClosureInSecond (concaveClosureInFirst K) ≤ concaveClosureInFirst (convexClosureInSecond K) →
    IsConcaveConvexOn Set.univ Set.univ (convexClosureInSecond (concaveClosureInFirst K)) →
    IsConcaveConvexOn Set.univ Set.univ (concaveClosureInFirst (convexClosureInSecond K)) →
    IsConvexClosedInSecond (convexClosureInSecond (concaveClosureInFirst K)) →
    IsConcaveClosedInFirst (concaveClosureInFirst (convexClosureInSecond K)) →
    ((∀ u x, convexClosureInSecond (concaveClosureInFirst K) u x ≠ ⊥) ∧
      ∀ u x, convexClosureInSecond (concaveClosureInFirst K) u x ≠ ⊤) →
    (∃ F : (Fin m → ℝ) → (Fin n → ℝ) → EReal,
      ClosedConvexBifunction F ∧
        (∀ u x, F u x ≠ ⊥) ∧
        convexClosureInSecond (concaveClosureInFirst K) = convexBifunctionClosedKernel F ∧
        concaveClosureInFirst (convexClosureInSecond K) = parameterBiconjugatePairing F) →
    (∀ {F G : (Fin m → ℝ) → (Fin n → ℝ) → EReal},
      IsClosedConvexBifunction F →
      IsClosedConvexBifunction G →
      (∀ u xStar, convexBifunctionClosedKernel F u xStar =
        convexBifunctionClosedKernel G u xStar) →
      F = G) →
    ∃! F : (Fin m → ℝ) → (Fin n → ℝ) → EReal,
      IsClosedConvexBifunction F ∧
        convexClosureInSecond (concaveClosureInFirst K) = convexBifunctionClosedKernel F ∧
        concaveClosureInFirst (convexClosureInSecond K) = parameterBiconjugatePairing F

private lemma false_of_unrestricted_representation_constTop_zero
    (hScheme : UnrestrictedMixedClosureRepresentation) :
    False :=
  constTop_zero_no_representation (unrestricted_representation_at_constTop_zero hScheme).exists

/-- The constant-top kernel in dimension zero refutes the unrestricted mixed-closure
representation scheme. -/
theorem not_unrestrictedMixedClosureRepresentation :
    ¬ UnrestrictedMixedClosureRepresentation :=
  false_of_unrestricted_representation_constTop_zero

private lemma constTop_zero_nonfinite_and_no_unique_representation :
    let K : ((Fin 0 → ℝ) → (Fin 0 → ℝ) → EReal) := fun _ _ => (⊤ : EReal)
    let hK : IsConcaveConvexOn Set.univ Set.univ K := constTop_zero_isConcaveConvex
    ¬ ((∀ u x, convexClosureInSecond (concaveClosureInFirst K) u x ≠ ⊥) ∧
      ∀ u x, convexClosureInSecond (concaveClosureInFirst K) u x ≠ ⊤) ∧
      ¬ ∃! F : (Fin 0 → ℝ) → (Fin 0 → ℝ) → EReal,
          IsClosedConvexBifunction F ∧
            convexClosureInSecond (concaveClosureInFirst K) = convexBifunctionClosedKernel F ∧
            concaveClosureInFirst (convexClosureInSecond K) = iteratedConvexPairing F := by
  intro K hK
  constructor
  · simpa [K, hK] using
      constTop_zero_lowerClosure_not_finite
  · simpa [K, hK] using constTop_zero_no_unique_representation

/-- For a concave-convex kernel with ordered concave-convex mixed closures, the specified
one-sided closedness and a finite lower closure, assume a graph-closed convex realization
without bottom values and injectivity of pairing on image-closed bifunctions. There is
then a unique image-closed convex bifunction whose Fenchel pairing gives the lower closure
and whose parameter biconjugate pairing gives the upper closure. -/
theorem existsUnique_imageClosed_of_mixedClosure_realization
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) (h : IsConcaveConvexOn Set.univ Set.univ K)
    (hOrder : convexClosureInSecond (concaveClosureInFirst K) ≤ concaveClosureInFirst (convexClosureInSecond K))
    (hLowerOrient : IsConcaveConvexOn Set.univ Set.univ (convexClosureInSecond (concaveClosureInFirst K)))
    (hUpperOrient : IsConcaveConvexOn Set.univ Set.univ (concaveClosureInFirst (convexClosureInSecond K)))
    (hLowerClosed : IsConvexClosedInSecond (convexClosureInSecond (concaveClosureInFirst K)))
    (hUpperClosed : IsConcaveClosedInFirst (concaveClosureInFirst (convexClosureInSecond K)))
    (hLowerNoTopBot :
      ((∀ u x, convexClosureInSecond (concaveClosureInFirst K) u x ≠ ⊥) ∧
      ∀ u x, convexClosureInSecond (concaveClosureInFirst K) u x ≠ ⊤))
    (hRealization :
      ∃ F : (Fin m → ℝ) → (Fin n → ℝ) → EReal,
        ClosedConvexBifunction F ∧
          (∀ u x, F u x ≠ ⊥) ∧
          convexClosureInSecond (concaveClosureInFirst K) = convexBifunctionClosedKernel F ∧
          concaveClosureInFirst (convexClosureInSecond K) =
            parameterBiconjugatePairing F)
    (hPairingInjective :
      ∀ {F G : (Fin m → ℝ) → (Fin n → ℝ) → EReal},
        IsClosedConvexBifunction F →
        IsClosedConvexBifunction G →
        (∀ u xStar, convexBifunctionClosedKernel F u xStar =
          convexBifunctionClosedKernel G u xStar) →
        F = G) :
    ∃! F : (Fin m → ℝ) → (Fin n → ℝ) → EReal,
      IsClosedConvexBifunction F ∧
        convexClosureInSecond (concaveClosureInFirst K) = convexBifunctionClosedKernel F ∧
        concaveClosureInFirst (convexClosureInSecond K) = parameterBiconjugatePairing F := by
  rcases hRealization with ⟨F, hClosed, hNoBot, hLowerRep, hUpperRep⟩
  have hClosedImage : IsClosedConvexBifunction F :=
    imageClosed_of_closedConvex_of_noBot hClosed hNoBot
  refine ⟨F, ?_, ?_⟩
  · exact ⟨hClosedImage, hLowerRep, hUpperRep⟩
  · intro G hG
    rcases hG with ⟨hClosedG, hLowerG, _hUpperG⟩
    have hPairEq :
        ∀ u xStar, convexBifunctionClosedKernel G u xStar = convexBifunctionClosedKernel F u xStar := by
      intro u xStar
      calc
        convexBifunctionClosedKernel G u xStar = convexClosureInSecond (concaveClosureInFirst K) u xStar := by
          exact (congrArg (fun H => H u xStar) hLowerG).symm
        _ = convexBifunctionClosedKernel F u xStar :=
          congrArg (fun H => H u xStar) hLowerRep
    exact hPairingInjective hClosedG hClosedImage hPairEq

/-- Under the admissibility, graph-closed realization and pairing-injectivity hypotheses,
the mixed closures have a unique image-closed realization. -/
theorem admissibleMixedClosureRepresentation :
    AdmissibleMixedClosureRepresentation := by
  intro m n K h hOrder hLowerOrient hUpperOrient hLowerClosed hUpperClosed hLowerNoTopBot
    hRealization hPairingInjective
  exact
    existsUnique_imageClosed_of_mixedClosure_realization K h hOrder hLowerOrient hUpperOrient hLowerClosed hUpperClosed
      hLowerNoTopBot hRealization hPairingInjective

private lemma exists_nonfinite_kernel_without_representation :
    ∃ (m n : ℕ) (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) (h : IsConcaveConvexOn Set.univ Set.univ K),
      ¬ ((∀ u x, convexClosureInSecond (concaveClosureInFirst K) u x ≠ ⊥) ∧
      ∀ u x, convexClosureInSecond (concaveClosureInFirst K) u x ≠ ⊤) ∧
      ¬ ∃! F : (Fin m → ℝ) → (Fin n → ℝ) → EReal,
          IsClosedConvexBifunction F ∧
            convexClosureInSecond (concaveClosureInFirst K) = convexBifunctionClosedKernel F ∧
            concaveClosureInFirst (convexClosureInSecond K) = iteratedConvexPairing F := by
  let K : ((Fin 0 → ℝ) → (Fin 0 → ℝ) → EReal) := fun _ _ => (⊤ : EReal)
  let hK : IsConcaveConvexOn Set.univ Set.univ K :=
    constTop_zero_isConcaveConvex
  have hSeparated :
      ¬ ((∀ u x, convexClosureInSecond (concaveClosureInFirst K) u x ≠ ⊥) ∧
      ∀ u x, convexClosureInSecond (concaveClosureInFirst K) u x ≠ ⊤) ∧
        ¬ ∃! F : (Fin 0 → ℝ) → (Fin 0 → ℝ) → EReal,
            IsClosedConvexBifunction F ∧
              convexClosureInSecond (concaveClosureInFirst K) = convexBifunctionClosedKernel F ∧
              concaveClosureInFirst (convexClosureInSecond K) =
                iteratedConvexPairing F := by
    simpa [K, hK] using
      constTop_zero_nonfinite_and_no_unique_representation
  exact ⟨0, 0, K, hK, hSeparated.1, hSeparated.2⟩

/-- The conditional scheme holds, and a concave-convex kernel exists with a nonfinite
lower closure and a failure of unique representation by the two convex pairings. -/
theorem admissibleRepresentation_and_unrestricted_obstruction :
    AdmissibleMixedClosureRepresentation ∧
      ∃ (m n : ℕ) (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) (h : IsConcaveConvexOn Set.univ Set.univ K),
        ¬ ((∀ u x, convexClosureInSecond (concaveClosureInFirst K) u x ≠ ⊥) ∧
      ∀ u x, convexClosureInSecond (concaveClosureInFirst K) u x ≠ ⊤) ∧
        ¬ ∃! F : (Fin m → ℝ) → (Fin n → ℝ) → EReal,
            IsClosedConvexBifunction F ∧
              convexClosureInSecond (concaveClosureInFirst K) = convexBifunctionClosedKernel F ∧
              concaveClosureInFirst (convexClosureInSecond K) = iteratedConvexPairing F := by
  constructor
  · exact admissibleMixedClosureRepresentation
  · exact exists_nonfinite_kernel_without_representation

end Bifunction
