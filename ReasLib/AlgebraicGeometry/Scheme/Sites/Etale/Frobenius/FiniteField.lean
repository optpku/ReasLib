/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Frobenius.IteratedRelative.Etale
public import ReasLib.AlgebraicGeometry.Scheme.Frobenius.FiniteField
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.PullbackIso

/-!
# Frobenius over finite fields and étale pullback

This module re-exports the iterated relative Frobenius setup for étale
morphisms and the finite field rank, the exponent of the characteristic prime
in the field's cardinality. It also re-exports the identification of pullback
on abelian sheaves with the identity when an endomorphism acts on the small
étale site by a functor naturally isomorphic to the identity.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Hom
open scoped AlgebraicGeometry

universe u v w

noncomputable section

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k] [Fintype k]
variable {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]

end AlgebraicGeometry.SchemeOverField
