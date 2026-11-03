/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Derived.LowerShriek
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Quasicoherent.LowerShriek
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.FlatBaseChange

/-!
# Quasi-coherence of derived module lower shriek

Derived lower shriek of a quasi-coherent module on the lisse-étale or flat-fppf
site of an algebraic stack has locally quasi-coherent cohomology with flat base
change. For fppf modules these properties are expressed after étale restriction.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicStack
open AlgebraicGeometry.GroupoidsOver CategoryTheory
open ComplexShape RingedSite.Cocontinuous

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicStack
