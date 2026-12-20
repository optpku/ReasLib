/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.SaddleEquivalence
public import ReasLib.Analysis.Convex.Bifunction.ImageClosed
public import ReasLib.Analysis.Convex.Bifunction.Domain
import ReasLib.Analysis.Convex.Bifunction.ProperAdjoint
public import Mathlib.Analysis.Convex.Intrinsic

/-!
# Saddle representations of convex bifunctions

For an image-closed convex bifunction, taking the Fenchel conjugate in the
decision variable gives a concave-convex kernel. The bifunction's canonical
class is the saddle-equivalence class of this kernel. If the kernel is closed,
every member of its class is closed.

`Bifunction.ClosedRepresentativeIdentities` records the partial closure,
effective domain, conjugacy, and relative interior identities for a
representative. These identities imply saddle properness when the bifunction
is image-closed and proper and its canonical kernel equals the coordinate
adjoint pairing. `Bifunction.HasUniqueClosedClassRealizations` states the
converse realization property as a proposition.
-/

@[expose] public section

open Set

namespace Bifunction

variable {m n : ℕ}

private lemma closedKernel_isConcaveConvex
    {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal} (hF : IsClosedConvexBifunction F) :
    IsConcaveConvexOn univ univ (convexBifunctionClosedKernel F) := by
  refine ⟨fun xStar _ => hF.1.2 xStar, ?_⟩
  intro u _
  change ERealFunction.IsJensenConvexOn univ (ERealConvex.fenchelConjugate (F u))
  by_cases h : ∃ x, F u x ≠ ⊤
  · exact ERealFunction.isJensenConvexOn_univ_of_convexFunction
      (fenchelConjugate_closedConvex n (F u)).2
      (fenchelConjugate_ne_bot_of_exists_ne_top n (F u) h)
  · have hTop : F u = constPosInf n := by
      funext x
      exact not_ne_iff.mp (fun hx => h ⟨x, hx⟩)
    rw [hTop, fenchelConjugate_constPosInf]
    intro x y hx hy a b ha hb hab hxy
    exact bot_le

/-- The sectionwise Fenchel kernel of an image-closed convex bifunction belongs to its
saddle-equivalence class. -/
theorem closedKernel_mem_omegaClass
    {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal} (hF : IsClosedConvexBifunction F) :
    convexBifunctionClosedKernel F ∈ omegaClassOfConvexBifunction F := by
  have hKernel := closedKernel_isConcaveConvex hF
  exact mem_omegaClassOfConvexBifunction.mpr ⟨hKernel, hKernel, rfl, rfl⟩

/-- Every member of the saddle-equivalence class of a closed canonical kernel is closed. -/
theorem isClosed_of_mem_omegaClass
    {F K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hClosed : IsClosedConcaveConvexKernel (convexBifunctionClosedKernel F))
    (hK : K ∈ omegaClassOfConvexBifunction F) : IsClosedConcaveConvexKernel K := by
  obtain ⟨hK, hKernel, hCl₁, hCl₂⟩ := mem_omegaClassOfConvexBifunction.mp hK
  exact isClosed_of_saddleEquivalent hClosed ⟨hKernel, hK, hCl₁.symm, hCl₂.symm⟩

/-- The closed-representative identities for a bifunction `F` and kernel `K`: both raw
partial closures of `K` are the canonical kernel, its effective domain is the product of
the uniform domains, its sectionwise conjugates recover `F` and its concave adjoint, and it
agrees with the canonical kernel whenever either coordinate lies in its intrinsic interior. -/
def ClosedRepresentativeIdentities
    (F K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) : Prop :=
  concaveClosureInFirst K = convexBifunctionClosedKernel F ∧
    convexClosureInSecond K = convexBifunctionClosedKernel F ∧
    saddleEffectiveDomain K =
      convexBifunctionDomain F ×ˢ convexBifunctionKernelAdjointDomain F ∧
    (∀ u x, F u x = ERealConvex.fenchelConjugate (K u) x) ∧
    (∀ xStar uStar,
      ERealConvex.concaveConjugate (fun u => convexBifunctionClosedKernel F u xStar) uStar =
        ERealConvex.concaveConjugate (fun u => K u xStar) uStar) ∧
    ∀ u xStar,
      u ∈ intrinsicInterior ℝ (convexBifunctionDomain F) ∨
          xStar ∈ intrinsicInterior ℝ (convexBifunctionKernelAdjointDomain F) →
        K u xStar = convexBifunctionClosedKernel F u xStar

/-- A kernel satisfying the closed-representative identities has nonempty saddle effective
domain if it represents an image-closed proper convex bifunction whose sectionwise Fenchel
kernel equals the coordinate adjoint pairing. -/
theorem isProperSaddleFunction_of_closedRepresentativeIdentities
    {F K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hF : IsClosedConvexBifunction F) (hproper : IsProperConvexBifunction F)
    (hPairing : convexBifunctionClosedKernel F = adjointPairingCoord F)
    (hK : ClosedRepresentativeIdentities F K) :
    IsProperSaddleFunction K := by
  obtain ⟨_, hPrimal, hAdjoint⟩ := adjointCoord_proper_and_domains_nonempty F hF hproper
  apply Set.nonempty_iff_ne_empty.mp
  rw [hK.2.2.1]
  change (saddleFirstDomain (convexBifunctionClosedKernel F) ×ˢ
    saddleSecondDomain (convexBifunctionClosedKernel F)).Nonempty
  rw [saddleFirstDomain_closedKernel_eq_effectiveDomain F,
    saddleSecondDomain_closedKernel_eq_adjointEffectiveDomain F hPairing]
  exact hPrimal.prod hAdjoint

/-- Every closed concave-convex equivalence class in dimensions `m` and `n` is realized
as the canonical saddle-equivalence class of a unique image-closed convex bifunction. -/
def HasUniqueClosedClassRealizations (m n : ℕ) : Prop :=
  ∀ Omega : Set ((Fin m → ℝ) → (Fin n → ℝ) → EReal),
    IsClosedConcaveConvexEquivalenceClass Omega →
      ∃! G : (Fin m → ℝ) → (Fin n → ℝ) → EReal,
        IsClosedConvexBifunction G ∧ Omega = omegaClassOfConvexBifunction G

end Bifunction

/-- For an image-closed convex bifunction `F`, the canonical class `Ω(F)` is the
saddle-equivalence class of its canonical closed kernel. -/
theorem omegaClassOfConvexBifunction_eq_saddleEquivalenceClass {m n : ℕ}
    (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (hF : IsClosedConvexBifunction F) :
    omegaClassOfConvexBifunction F =
      {K | Bifunction.saddleEquivalent K (convexBifunctionClosedKernel F)} :=
  rfl
