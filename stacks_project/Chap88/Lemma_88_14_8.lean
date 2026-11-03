/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.AdicCompletion.LocalizationAway.Ideal
import StacksCheckRecall

/-!
# Prime ideals after completed principal localization

If `A` is an adic Noetherian topological ring, `p` is prime, and `f` maps to a
unit in `A ⧸ p`, then the extended ideal of `p` in the completed principal
localization `completedPrincipalLocalization I f` is prime, and it is identified
with `p ⊗[A] completedPrincipalLocalization I f` and with the completion of
`LocalizedModule.Away f p`. The quotient `A ⧸ p` is identified with the
corresponding quotient of the completed localization and with
`(A ⧸ p) ⊗[A] completedPrincipalLocalization I f`.
-/

@[expose] public section

open scoped TensorProduct

universe u

namespace completedPrincipalLocalization

variable {A : Type u} [CommRing A] [TopologicalSpace A]
  [TopologicalRing.IsAdicRing A] [IsNoetherianRing A]

/- Lemma 88.14.8: a prime ideal remains prime after completed principal
localization at an element that is a unit modulo the ideal, with the tensor,
localized-completion, quotient, and quotient-tensor identifications below. -/

#check (completedPrincipalLocalization.map_ofTensor_linearEquiv :
  ∀ (I p : Ideal A) (f : A),
    p ⊗[A] completedPrincipalLocalization I f ≃ₗ[A]
      (p.map (algebraMap A (completedPrincipalLocalization I f))).restrictScalars A)

#check (completedPrincipalLocalization.map_ofTensor_linearEquiv_apply :
  ∀ (I p : Ideal A) (f : A)
    (x : A) (hx : x ∈ p) (b : completedPrincipalLocalization I f),
    (map_ofTensor_linearEquiv I p f (⟨x, hx⟩ ⊗ₜ b)).1 = x • b)

#check (completedPrincipalLocalization.localizedCompletion_linearEquiv :
  ∀ (I p : Ideal A) (f : A),
    AdicCompletion (I.map (algebraMap A (Localization.Away f)))
        (LocalizedModule.Away f p) ≃ₗ[completedPrincipalLocalization I f]
      p.map (algebraMap A (completedPrincipalLocalization I f)))

#check (completedPrincipalLocalization.localizedCompletion_linearEquiv_apply :
  ∀ (I p : Ideal A) (f : A)
    (x : AdicCompletion (I.map (algebraMap A (Localization.Away f)))
      (LocalizedModule.Away f p)),
    (localizedCompletion_linearEquiv I p f x).1 =
      AdicCompletion.map (I.map (algebraMap A (Localization.Away f)))
        (LocalizedModule.map (Submonoid.powers f) p.subtype) x)

end completedPrincipalLocalization
