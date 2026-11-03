/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.SpecialFiber
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Hom

/- Exercise 111.51.3: if `f : X ⟶ Spec (CommRingCat.of R)` is proper, `R` is a discrete
valuation ring with residue field `k`, and the scheme-theoretic fibre
`X ×_{Spec R} Spec(k)` is empty, then `X` is empty. -/

/- Emptiness of the scheme-theoretic fibre of `f` at the closed point of `Spec R` is
equivalent to emptiness of the pullback of `f` along `Spec.map` of the residue
homomorphism `IsLocalRing.residue R`. -/

end AlgebraicGeometry.Scheme.Hom
