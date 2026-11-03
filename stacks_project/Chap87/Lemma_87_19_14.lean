/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalSpectrum.EtaleCompletion.Surjective
public import ReasLib.RingTheory.Topology.WeaklyAdmissible.FaithfullyFlat
import StacksCheckRecall

/-!
# Surjectivity of étale Spf maps versus faithful flatness

In the setup of Lemma 87.19.13, the morphism `Spf((A)^∧) ⟶ Spf(B)`
associated to an étale `B`-algebra `A` is surjective if and only if
`B → A` is faithfully flat, equivalently if and only if this holds after
quotienting by a weak ideal of definition of `B`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalRing
open AlgebraicGeometry.AffineFormalAlgebraicSpace AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AffineFormalAlgebraicSpace

variable {S : Scheme.{u}} {B : Type u} [CommRing B] [TopologicalSpace B]
  [TopologicalRing.IsWeaklyAdmissibleRing B] (hB : Spec (.of B) ⟶ S)
  [HasWeakSheafify (Scheme.fppfTopology.over S) (Type u)]
  (A : Type u) [CommRing A] [Algebra B A] [Algebra.Etale B A]

/- Lemma 87.19.14: With notation and assumptions as in Lemma 87.19.13, let
`f : X ⟶ Y` correspond to `B → (A)^∧`, where `Y = Spf(B)` and
`X = Spf((A)^∧)` for an étale `B`-algebra `A`. The following are equivalent:
`f` is surjective, `B → A` is faithfully flat, for every weak ideal of
definition `J ⊂ B` the map `B ⧸ J → A ⧸ J A` is faithfully flat, and for some
such `J` the map `B ⧸ J → A ⧸ J A` is faithfully flat. -/

/- `Spf((A)^∧) ⟶ Spf(B)` is surjective on scheme Yoneda pullbacks if and only if
`algebraMap B A` is faithfully flat. -/

/- `algebraMap B A` is faithfully flat if and only if
`algebraMap (B ⧸ J) (A ⧸ J A)` is faithfully flat for every weak ideal of
definition `J ⊂ B`. -/

/- `algebraMap B A` is faithfully flat if and only if
`algebraMap (B ⧸ J) (A ⧸ J A)` is faithfully flat for some weak ideal of
definition `J ⊂ B`. -/

end AlgebraicGeometry.AffineFormalAlgebraicSpace
