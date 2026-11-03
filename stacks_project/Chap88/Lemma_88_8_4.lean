/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Morphisms.Etale.Complement
public import ReasLib.RingTheory.AdicCompletion.RigEtale.EtaleOverComplement

/-!
# Completions of finite-type algebras étale away from V(I)

Lemma 88.8.4 relates étaleness of a finite-type algebra over `Spec(A) \ V(I)`
with rig-étaleness of its `I`-adic completion in the sense of Lemma 88.8.2.
-/

@[expose] public section

universe u

open Algebra Algebra.NaiveCotangent.Adic AlgebraicGeometry

/- Lemma 88.8.4 -/

