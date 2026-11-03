/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Affine
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

/- Lemma 36.7.3 (1): on `Spec A`, the coherator is naturally isomorphic to affine global
sections followed by the associated quasicoherent module functor. -/

/- Lemma 36.7.3 (2): on `Spec A`, the derived coherator is naturally isomorphic to derived
global sections, restriction along `A ≅ Γ(Spec A, 𝒪)`, and the derived associated-module
functor. -/

/- Lemma 36.7.3 (3): on `Spec A`, the derived coherator restricted to objects with
quasicoherent cohomology is a quasi-inverse to the canonical comparison functor. -/

