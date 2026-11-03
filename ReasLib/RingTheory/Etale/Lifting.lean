/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Infinitesimal lifting for formally etale algebras

The canonical owner is Mathlib's `Algebra.FormallyEtale`.  This leaf exposes
its unique-lift formulation over an ambient algebra structure, so public
statements do not install a ring homomorphism's algebra structure with a
`letI`.
-/

universe u v w

namespace Algebra.FormallyEtale

variable {R : Type u} {S : Type v}
variable [CommRing R] [CommRing S] [Algebra R S]

/- Proof strategy: rewrite `Function.Bijective` in
`Algebra.FormallyEtale.iff_comp_bijective` as pointwise unique existence. -/

/- Proof strategy: evaluate `Algebra.FormallyEtale.comp_bijective R S I hI`
at `g` and rewrite bijectivity as unique existence. -/

/- Proof strategy: apply the reverse direction of `iff_existsUnique_lift`. -/

end Algebra.FormallyEtale
