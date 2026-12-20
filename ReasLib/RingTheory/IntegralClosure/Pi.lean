/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.Localization.TotalQuotient
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Integrality in finite products

Integrality in a finite dependent product is equivalent to integrality in
every coordinate. This also describes its integral closure and its property of
being integrally closed.
-/

universe u v w

namespace IsIntegral

end IsIntegral

namespace integralClosure

/-- The total-quotient comparison restricts to a map from the integral closure
of a ring to the product of the integral closures of its minimal-prime
quotients. -/
noncomputable def totalQuotientToFractionRingPi (R : Type u) [CommRing R] :
    integralClosure R (Localization.totalQuotientRing R) →+*
      ((q : minimalPrimes R) →
        integralClosure (R ⧸ q.1) (FractionRing (R ⧸ q.1))) := by
  classical
  refine RingHom.pi fun q ↦ ?_
  let qQuot := R ⧸ q.1
  have hqMap :
      nonZeroDivisors R ≤
        Submonoid.comap (Ideal.Quotient.mk q.1) (nonZeroDivisors qQuot) := by
    intro x hx
    have hx_not_mem_q : x ∉ q.1 := by
      intro hxq
      exact Set.disjoint_left.mp
        (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes q.2) hxq hx
    change Ideal.Quotient.mk q.1 x ∈ nonZeroDivisors qQuot
    rw [mem_nonZeroDivisors_iff_ne_zero]
    exact fun hxq ↦ hx_not_mem_q (Ideal.Quotient.eq_zero_iff_mem.mp hxq)
  let qMapHom : Localization.totalQuotientRing R →+* FractionRing qQuot :=
    IsLocalization.map (FractionRing qQuot) (Ideal.Quotient.mk q.1) hqMap
  let qMap : Localization.totalQuotientRing R →ₐ[R] FractionRing qQuot :=
    { toRingHom := qMapHom
      commutes' := fun r ↦ by
        exact IsLocalization.map_eq hqMap r }
  exact
    RingHom.codRestrict
      (qMap.toRingHom.comp
        (integralClosure R (Localization.totalQuotientRing R)).val.toRingHom)
      (integralClosure qQuot (FractionRing qQuot)).toSubring
      (fun x ↦ by
        change IsIntegral qQuot
          (qMap ((integralClosure R (Localization.totalQuotientRing R)).val x))
        exact IsIntegral.tower_top (IsIntegral.map qMap x.2))

end integralClosure
