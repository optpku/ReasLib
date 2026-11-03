/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.FieldTheory.Galois.IntegralClosure.ResidueField
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-!
# Lemma 15.113.4

@stack 09ED
-/

@[expose] public section

open Ideal IsLocalRing
open scoped Pointwise

universe u v w

/-
Lemma 15.113.4 (tag 09ED): Let `A` be a discrete valuation ring with fraction
field `K` and residue field `κ`, let `L/K` be finite Galois, and let
`B = integralClosure A L`.  For a maximal ideal `m` of `B`, the extension
`κ(m) / κ` is normal and the decomposition-group map is surjective.  The
separability condition is independent of the chosen maximal ideal; when it
holds, the extension is Galois and the same map is surjective onto its Galois
group.

The four checks below split the source's independent mathematical clauses.
The reusable normality, stabilizer, orbit-separability, and Galois bridges are
owned by `integralClosure.ResidueField`.
-/

section

variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable {K : Type v} [Field K] [Algebra A K] [IsFractionRing A K]
variable {L : Type w} [Field L] [Algebra A L] [Algebra K L]
variable [IsScalarTower A K L] [IsGalois K L] [FiniteDimensional K L]

/- Lemma 15.113.4 (1): normality of the residue-field extension. -/

/- Lemma 15.113.4 (2) and (4): the decomposition-group map is onto the residue-field
automorphism group.  Under the source's separability hypothesis this is the stated map onto the
Galois group, so the same stronger canonical theorem covers both numbered clauses. -/

/- Lemma 15.113.4, separability hypothesis: separability for one maximal ideal is equivalent to
separability for every maximal ideal.  The reusable owner only needs equality
of the two contractions; maximality supplies that equality here. -/

/- Lemma 15.113.4 (3): a separable residue-field extension is Galois. -/

end
