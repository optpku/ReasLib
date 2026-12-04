/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.AffineEvaluation
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.Adequacy
public import ReasLib.Algebra.Amitsur.Acyclic
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Adequacy.FlatBaseChange

/-!
# Sheafification and adequacy on standard scheme sites

This module gathers affine evaluation and adequacy with the algebraic
ingredients for studying sheafification. It re-exports the Amitsur complex
for faithfully flat descent and the flat base change infrastructure for
module-valued functors.
-/

@[expose] public section

open CategoryTheory Opposite
open AlgebraicGeometry

universe u

namespace SheafOfModules

variable {S : Scheme.{u}} {τ : StandardTopology}

end SheafOfModules
