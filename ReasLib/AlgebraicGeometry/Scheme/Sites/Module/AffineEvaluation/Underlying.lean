/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.AffineEvaluation
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Underlying

/-!
# Underlying module data for affine evaluation

This module re-exports affine evaluation of module sheaves and the underlying
module data for functors on algebras over a fixed ring. The affine evaluation
framework includes the object over a scheme obtained by composing the spectrum
map of an algebra with a given map from the spectrum of its base ring.
-/

@[expose] public section

open CategoryTheory Opposite
open AlgebraicGeometry

universe u

namespace SheafOfModules

variable {S : Scheme.{u}} {τ : StandardTopology}

end SheafOfModules
