/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pullback
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Below.Basic

/-!
# Pullback and bounded-below derived categories

This module re-exports the quasi-coherent pullback setup and the functor
from the bounded-below homotopy category to the bounded-below derived
category induced by an additive functor. The latter comes with
compatibility with cohomological shifts.
-/

@[expose] public section

open CategoryTheory Opposite
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.QCoh.pullback

end AlgebraicGeometry.Scheme.QCoh.pullback

namespace AlgebraicGeometry.Scheme.QCoh

end AlgebraicGeometry.Scheme.QCoh
