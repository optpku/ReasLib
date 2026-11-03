/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Kaehler.ExtendedConormal
import StacksCheckRecall

/-!
# Functoriality of the extended conormal sequence

A map of `Λ`-algebras `B → A` equipped with compatible `Λ`-algebra surjections
onto a common `k` induces a commutative diagram of extended conormal sequences
with exact rows. The outer vertical maps are identities on `H1Cotangent Λ k`
and on `Ω[k⁄Λ]`.
-/

@[expose] public section

open Algebra KaehlerDifferential
open scoped TensorProduct

universe u v w x

/- 90.3.10.3 (1) For a map of `Λ`-algebras `B → A` equipped with compatible
`Λ`-algebra surjections onto `k`, the square relating
`H1Cotangent Λ k → ker(B → k)/ker²` and `H1Cotangent Λ k → ker(A → k)/ker²`
commutes. The outer vertical map is the identity on `H1Cotangent Λ k`. -/

/- 90.3.10.3 (2) In the same tower, the square relating the conormal maps
`d_B` and `d_A` commutes: `tensorMapBaseChange` intertwines the `k`-linear
extensions of `kerCotangentToTensor`. -/

/- 90.3.10.3 (3) In the same tower, the square relating the Kähler base-change
maps to `Ω[k⁄Λ]` commutes, so the outer vertical map on `Ω[k⁄Λ]` is the
identity. -/

#check (KaehlerDifferential.mapBaseChange_surjective :
    ∀ (Λ : Type u) [CommRing Λ] (A : Type v) (k : Type w)
    [CommRing A] [CommRing k]
    [Algebra Λ A] [Algebra A k] [Algebra Λ k] [IsScalarTower Λ A k],
    Function.Surjective (algebraMap A k) → Function.Surjective (mapBaseChange Λ A k))
