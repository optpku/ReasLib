/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.ClosedImmersion.InternalHom

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

/- Lemma 48.9.7: a chosen right adjoint to derived pushforward along a
pseudo-coherent closed immersion restricts to a functor naturally isomorphic to
derived internal Hom from `𝒪_Z` on bounded-below quasicoherent derived categories. -/

