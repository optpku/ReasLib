/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.FormalObject.ResidueChange
import StacksCheckRecall

/-!
# Versal formal objects after change of residue field

In Situation 90.29.1, a versal formal object of `p` over a complete local base
in `CompleteLocalAlgCat Λ k` yields a mixed-residue local `Λ`-algebra map that is
formally smooth for the `m_S`-adic topology, together with a versal formal object
of `residueChangeOver p`.
-/

@[expose] public section

open CategoryTheory IsLocalRing
open ArtinianLocalAlgCat

universe u

variable {Λ k l : Type u} [CommRing Λ] [IsNoetherianRing Λ]
  [Field k] [Algebra Λ k] [Module.Finite Λ k]
  [Field l] [Algebra Λ l] [Module.Finite Λ l]
  [Algebra k l] [IsScalarTower Λ k l] [Module.Finite k l]
variable {F : Type (u + 1)} [Category.{u + 1} F]

/- Lemma 90.29.6: with notation and assumptions as in Situation 90.29.1, if `ξ`
is a versal formal object for `p` lying over `ξ.base` in
`CompleteLocalAlgCat Λ k`, then there exist `S` in `CompleteLocalAlgCat Λ l` and
a local `Λ`-algebra homomorphism `ξ.base.carrier →ₐ[Λ] S.carrier` which is
formally smooth for the `m_S`-adic topology and induces the given field
extension `l / k` on residue fields, and a versal formal object of
`residueChangeOver Λ k l p` lying over `S`. -/

