/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.Pairing
public import ReasLib.Analysis.Convex.Bifunction.SliceClosure
public import ReasLib.Analysis.Convex.Bifunction.SaddleFunction

/-!
# Saddle equivalence of bifunctions

Two extended-real concave-convex kernels on finite-dimensional real coordinate spaces
are saddle equivalent when their concave closures in the first variable agree and
their convex closures in the second variable agree. The module also defines the
corresponding relation that allows either saddle orientation.

A concave-convex kernel is closed if it is saddle equivalent to both of its partial
closures. When both closures are concave-convex, closedness is characterized by two
identities: applying the closures successively in either order gives the same result
as applying the outer closure alone. Closedness is invariant under saddle equivalence.

The class `omegaClassOfConvexBifunction F` consists of the kernels saddle equivalent to
the sectionwise Fenchel pairing of `F`.
-/

@[expose] public section

namespace Bifunction

variable {m n : ℕ}

/-- Two concave-convex kernels are saddle equivalent when their first partial closures
agree and their second partial closures agree. -/
def saddleEquivalent (K L : (Fin m → ℝ) → (Fin n → ℝ) → EReal) : Prop :=
  IsConcaveConvexOn Set.univ Set.univ K ∧ IsConcaveConvexOn Set.univ Set.univ L ∧
    concaveClosureInFirst K = concaveClosureInFirst L ∧
    convexClosureInSecond K = convexClosureInSecond L

/-- A closed concave-convex kernel is saddle equivalent to each of its partial closures. -/
def IsClosedConcaveConvexKernel (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) : Prop :=
  saddleEquivalent K (concaveClosureInFirst K) ∧ saddleEquivalent K (convexClosureInSecond K)

/-- Two kernels are equivalent in either saddle orientation when both have that global
orientation and their two corresponding raw coordinate closures agree. -/
def saddleEquivalentEitherOrientation (K L : (Fin m → ℝ) → (Fin n → ℝ) → EReal) : Prop :=
  saddleEquivalent K L ∨
    (IsConvexConcaveOn Set.univ Set.univ K ∧ IsConvexConcaveOn Set.univ Set.univ L ∧
      convexClosureInFirst K = convexClosureInFirst L ∧
      concaveClosureInSecond K = concaveClosureInSecond L)

/-- The right member of a saddle-equivalent pair is globally concave-convex. -/
lemma saddleEquivalent_right_isConcaveConvex
    {K L : (Fin m → ℝ) → (Fin n → ℝ) → EReal} (hEq : saddleEquivalent K L) :
    IsConcaveConvexOn Set.univ Set.univ L := by
  exact hEq.2.1

/-- The right member of a saddle-equivalent pair is a saddle function on the full product. -/
lemma saddleEquivalent_right_isSaddleOnUniv
    {K L : (Fin m → ℝ) → (Fin n → ℝ) → EReal} (hEq : saddleEquivalent K L) :
    IsSaddleFunctionOn (Set.univ : Set (Fin m → ℝ)) (Set.univ : Set (Fin n → ℝ)) L :=
  Or.inl (saddleEquivalent_right_isConcaveConvex hEq)

/-- For a closed concave-convex kernel, applying the raw closures in either order gives the
same result as applying the outer closure alone. -/
lemma mixedClosureIdentities_of_isClosed
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal} (hClosed : IsClosedConcaveConvexKernel K) :
    (concaveClosureInFirst (convexClosureInSecond K) = concaveClosureInFirst K) ∧
      (convexClosureInSecond (concaveClosureInFirst K) = convexClosureInSecond K) := by
  rcases hClosed with ⟨hEq₁, hEq₂⟩
  rcases hEq₁ with ⟨-, -, -, hMixed₂⟩
  rcases hEq₂ with ⟨-, -, hMixed₁, -⟩
  exact ⟨hMixed₁.symm, hMixed₂.symm⟩

/-- A globally concave-convex kernel is saddle equivalent to its first raw closure if that
closure is concave-convex and leaves the second raw closure unchanged. -/
private lemma saddleEquivalent_concaveClosureInFirst_of_mixed
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal} (hK : IsConcaveConvexOn Set.univ Set.univ K)
    (hCl₁K : IsConcaveConvexOn Set.univ Set.univ (concaveClosureInFirst K))
    (hMixed₂ : convexClosureInSecond (concaveClosureInFirst K) = convexClosureInSecond K) :
    saddleEquivalent K (concaveClosureInFirst K) := by
  refine ⟨hK, hCl₁K, ?_, ?_⟩
  · -- Applying `cl₁` twice does not change the first partial closure.
    exact (concaveClosureInFirst_idempotent K).symm
  · -- The second equality is exactly the second mixed fixed-point identity.
    exact hMixed₂.symm

/-- A globally concave-convex kernel is saddle equivalent to its second raw closure if that
closure is concave-convex and leaves the first raw closure unchanged. -/
private lemma saddleEquivalent_convexClosureInSecond_of_mixed
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal} (hK : IsConcaveConvexOn Set.univ Set.univ K)
    (hCl₂K : IsConcaveConvexOn Set.univ Set.univ (convexClosureInSecond K))
    (hMixed₁ : concaveClosureInFirst (convexClosureInSecond K) = concaveClosureInFirst K) :
    saddleEquivalent K (convexClosureInSecond K) := by
  refine ⟨hK, hCl₂K, ?_, ?_⟩
  · -- The first equality is exactly the first mixed fixed-point identity.
    exact hMixed₁.symm
  · -- Applying `cl₂` twice does not change the second partial closure.
    exact (convexClosureInSecond_idempotent K).symm

/-- A kernel and its two raw closures that are all globally concave-convex satisfy closedness
if each mixed closure equals its outer closure applied to the original kernel. -/
lemma isClosed_of_mixedClosureIdentities
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal} (hK : IsConcaveConvexOn Set.univ Set.univ K)
    (hCl₁K : IsConcaveConvexOn Set.univ Set.univ (concaveClosureInFirst K))
    (hCl₂K : IsConcaveConvexOn Set.univ Set.univ (convexClosureInSecond K))
    (hMixed :
      (concaveClosureInFirst (convexClosureInSecond K) = concaveClosureInFirst K) ∧
        (convexClosureInSecond (concaveClosureInFirst K) = convexClosureInSecond K)) :
    IsClosedConcaveConvexKernel K := by
  rcases hMixed with ⟨hMixed₁, hMixed₂⟩
  refine ⟨?_, ?_⟩
  · -- The first witness comes from `cl₁`-idempotence plus the second mixed identity.
    exact
      saddleEquivalent_concaveClosureInFirst_of_mixed
        hK hCl₁K hMixed₂
  · -- The second witness is the symmetric construction for `cl₂`.
    exact
      saddleEquivalent_convexClosureInSecond_of_mixed
        hK hCl₂K hMixed₁

/-- Both raw coordinate closures preserve global concave-convexity in dimensions `m` and `n`. -/
def PartialClosuresPreserveConcaveConvexity (m n : ℕ) : Prop :=
  ∀ K : (Fin m → ℝ) → (Fin n → ℝ) → EReal, IsConcaveConvexOn Set.univ Set.univ K →
    IsConcaveConvexOn Set.univ Set.univ (concaveClosureInFirst K) ∧
      IsConcaveConvexOn Set.univ Set.univ (convexClosureInSecond K)

/-- If a kernel and both its raw coordinate closures are globally concave-convex, closedness
is equivalent to each mixed closure agreeing with the corresponding outer closure. -/
theorem isClosed_iff_mixedClosureIdentities
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) (hK : IsConcaveConvexOn Set.univ Set.univ K)
    (hCl₁K : IsConcaveConvexOn Set.univ Set.univ (concaveClosureInFirst K))
    (hCl₂K : IsConcaveConvexOn Set.univ Set.univ (convexClosureInSecond K)) :
    IsClosedConcaveConvexKernel K ↔
      (concaveClosureInFirst (convexClosureInSecond K) = concaveClosureInFirst K) ∧
        (convexClosureInSecond (concaveClosureInFirst K) = convexClosureInSecond K) := by
  constructor
  · intro hClosed
    exact mixedClosureIdentities_of_isClosed hClosed
  · intro hMixed
    exact isClosed_of_mixedClosureIdentities hK hCl₁K hCl₂K hMixed

/-- Equality of the two raw closures transports the concave-first mixed closure identity. -/
private lemma transportConcaveClosureInFirst_mixed
    {K L : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hPc1 : concaveClosureInFirst K = concaveClosureInFirst L)
    (hPc2 : convexClosureInSecond K = convexClosureInSecond L)
    (hMixed₁K : concaveClosureInFirst (convexClosureInSecond K) = concaveClosureInFirst K) :
    concaveClosureInFirst (convexClosureInSecond L) = concaveClosureInFirst L := by
  calc
    concaveClosureInFirst (convexClosureInSecond L) =
        concaveClosureInFirst (convexClosureInSecond K) := by rw [← hPc2]
    _ = concaveClosureInFirst K := hMixed₁K
    _ = concaveClosureInFirst L := hPc1

/-- Equality of the two raw closures transports the convex-second mixed closure identity. -/
private lemma transportConvexClosureInSecond_mixed
    {K L : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hPc1 : concaveClosureInFirst K = concaveClosureInFirst L)
    (hPc2 : convexClosureInSecond K = convexClosureInSecond L)
    (hMixed₂K : convexClosureInSecond (concaveClosureInFirst K) = convexClosureInSecond K) :
    convexClosureInSecond (concaveClosureInFirst L) = convexClosureInSecond L := by
  calc
    convexClosureInSecond (concaveClosureInFirst L) =
        convexClosureInSecond (concaveClosureInFirst K) := by rw [← hPc1]
    _ = convexClosureInSecond K := hMixed₂K
    _ = convexClosureInSecond L := hPc2

/-- A kernel saddle equivalent to a closed concave-convex kernel inherits both mixed raw
closure identities. -/
lemma mixedClosureIdentities_of_saddleEquivalent
    {K L : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hK : IsClosedConcaveConvexKernel K) (hEq : saddleEquivalent K L) :
    (concaveClosureInFirst (convexClosureInSecond L) = concaveClosureInFirst L) ∧
      (convexClosureInSecond (concaveClosureInFirst L) = convexClosureInSecond L) := by
  rcases hEq with ⟨_, _, hPc1, hPc2⟩
  rcases mixedClosureIdentities_of_isClosed hK with
    ⟨hMixed₁K, hMixed₂K⟩
  have hMixed₁L : concaveClosureInFirst (convexClosureInSecond L) = concaveClosureInFirst L := by
    exact
      transportConcaveClosureInFirst_mixed hPc1 hPc2 hMixed₁K
  have hMixed₂L : convexClosureInSecond (concaveClosureInFirst L) = convexClosureInSecond L := by
    exact
      transportConvexClosureInSecond_mixed hPc1 hPc2 hMixed₂K
  exact ⟨hMixed₁L, hMixed₂L⟩

/-- A kernel saddle equivalent to a closed concave-convex kernel is closed. -/
theorem isClosed_of_saddleEquivalent {K L : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hK : IsClosedConcaveConvexKernel K) (hEq : saddleEquivalent K L) :
    IsClosedConcaveConvexKernel L := by
  rcases hK with ⟨hKCl₁, hKCl₂⟩
  rcases hEq with ⟨_, hLcc, hPc₁, hPc₂⟩
  have hCl₁Lcc : IsConcaveConvexOn Set.univ Set.univ (concaveClosureInFirst L) := by
    rw [← hPc₁]
    exact hKCl₁.2.1
  have hCl₂Lcc : IsConcaveConvexOn Set.univ Set.univ (convexClosureInSecond L) := by
    rw [← hPc₂]
    exact hKCl₂.2.1
  constructor
  · refine ⟨hLcc, hCl₁Lcc, ?_, ?_⟩
    · calc
        concaveClosureInFirst L = concaveClosureInFirst K := hPc₁.symm
        _ = concaveClosureInFirst (concaveClosureInFirst K) := hKCl₁.2.2.1
        _ = concaveClosureInFirst (concaveClosureInFirst L) := by rw [hPc₁]
    · calc
        convexClosureInSecond L = convexClosureInSecond K := hPc₂.symm
        _ = convexClosureInSecond (concaveClosureInFirst K) := hKCl₁.2.2.2
        _ = convexClosureInSecond (concaveClosureInFirst L) := by rw [hPc₁]
  · refine ⟨hLcc, hCl₂Lcc, ?_, ?_⟩
    · calc
        concaveClosureInFirst L = concaveClosureInFirst K := hPc₁.symm
        _ = concaveClosureInFirst (convexClosureInSecond K) := hKCl₂.2.2.1
        _ = concaveClosureInFirst (convexClosureInSecond L) := by rw [hPc₂]
    · calc
        convexClosureInSecond L = convexClosureInSecond K := hPc₂.symm
        _ = convexClosureInSecond (convexClosureInSecond K) := hKCl₂.2.2.2
        _ = convexClosureInSecond (convexClosureInSecond L) := by rw [hPc₂]

end Bifunction

section

variable {m n : ℕ}

/-- The class `Ω(F)` consists of the kernels saddle equivalent to the sectionwise Fenchel
pairing of `F`. The class is defined for arbitrary `F`. -/
def omegaClassOfConvexBifunction (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal) :
    Set ((Fin m → ℝ) → (Fin n → ℝ) → EReal) :=
  {K | Bifunction.saddleEquivalent K (convexBifunctionClosedKernel F)}

/-- A kernel belongs to `Ω(F)` exactly when it is saddle equivalent to the pairing of `F`. -/
theorem mem_omegaClassOfConvexBifunction
    {F K : (Fin m → ℝ) → (Fin n → ℝ) → EReal} :
    K ∈ omegaClassOfConvexBifunction F ↔
      Bifunction.saddleEquivalent K (convexBifunctionClosedKernel F) :=
  Iff.rfl

/-- A closed concave-convex equivalence class consists of all kernels saddle equivalent
to a closed concave-convex representative. -/
def IsClosedConcaveConvexEquivalenceClass
    (Omega : Set ((Fin m → ℝ) → (Fin n → ℝ) → EReal)) : Prop :=
  ∃ K : (Fin m → ℝ) → (Fin n → ℝ) → EReal,
    Bifunction.IsConcaveConvexOn Set.univ Set.univ K ∧ Bifunction.IsClosedConcaveConvexKernel K ∧
      Omega = {L | Bifunction.saddleEquivalent L K}

end
