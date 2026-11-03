/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Unramified.Monomorphism
import StacksCheckRecall

/-!
# Unramified monomorphisms of algebraic spaces

A morphism of algebraic spaces is unramified and a monomorphism if and only if
it is unramified and universally injective, if and only if it is locally of
finite type and a monomorphism, if and only if it is universally injective,
locally of finite type, and formally unramified. In this case it is also
representable, separated, and locally quasi-finite.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits
open scoped AlgebraicGeometry.AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 76.14.8 (1): Let `S` be a scheme. Let `f : X ⟶ Y` be a morphism of
algebraic spaces over `S`. The following are equivalent: `f` is unramified and
a monomorphism; `f` is unramified and universally injective; `f` is locally of
finite type and a monomorphism; `f` is universally injective, locally of finite
type, and formally unramified. -/

/- Lemma 76.14.8 (2): Let `S` be a scheme. Let `f : X ⟶ Y` be a morphism of
algebraic spaces over `S`. If `f` is unramified and a monomorphism, then `f` is
representable. -/

/- Lemma 76.14.8 (3): Let `S` be a scheme. Let `f : X ⟶ Y` be a morphism of
algebraic spaces over `S`. If `f` is unramified and universally injective, then
`f` is separated. -/

/- Lemma 76.14.8 (4): Let `S` be a scheme. Let `f : X ⟶ Y` be a morphism of
algebraic spaces over `S`. If `f` is unramified and a monomorphism, then `f` is
locally quasi-finite. -/

end AlgebraicGeometry.AlgebraicSpace
