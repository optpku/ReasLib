/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Constructible.FiniteEmbedding
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Sheaf
open AlgebraicGeometry

universe u w

/- Lemma 59.74.4 (1): a constructible sheaf of sets on the small étale site of a
quasi-compact quasi-separated scheme injects into a finite product of pushforwards of
constant sheaves of finite sets along finite finitely presented morphisms. -/

/- Lemma 59.74.4 (2): a constructible abelian sheaf on the small étale site of a
quasi-compact quasi-separated scheme injects into a finite coproduct of pushforwards of
constant sheaves of finite abelian groups along finite finitely presented morphisms. -/

/- Lemma 59.74.4 (3): for a Noetherian ring `Λ`, a constructible sheaf of `Λ`-modules on the
small étale site of a quasi-compact quasi-separated scheme injects into a finite coproduct of
pushforwards of constant sheaves of finite `Λ`-modules along finite finitely presented
morphisms. -/

