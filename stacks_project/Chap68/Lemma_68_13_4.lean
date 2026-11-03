/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Monomorphism.Field
import StacksCheckRecall

/-!
# Monomorphisms into an fppf Spec(k)-cover

A monomorphism of algebraic spaces into a target that admits a locally finitely
presented, surjective, flat morphism from the spectrum of a field is either
empty or an isomorphism.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 68.13.4: Let `S` be a scheme. Let `f : X ⟶ Y` be a monomorphism of
algebraic spaces over `S`. Assume there exists a field `k` and a locally
finitely presented, surjective, flat morphism
`g : ofOver (Over.mk σ) ⟶ Y` from `Spec (.of k)`. Then either
`IsEmpty (Points X)` or `IsIso f`. -/

/- A monomorphism of algebraic spaces over a scheme `S` into a target admitting
a locally finitely presented, surjective, flat morphism from `Spec (.of k)` is
an isomorphism if and only if the source is nonempty. -/

end AlgebraicGeometry.AlgebraicSpace
