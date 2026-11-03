/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.ProjectionFormula.RelativeExt
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Pushforward.Perfect.PseudoCoherentDual

@[expose] public section

/-!
# Representability of relative Ext

Relative Ext against a pseudo-coherent complex and a relatively perfect complex has a
pseudo-coherent representative on the base, unique up to isomorphism.
-/

open AlgebraicGeometry CategoryTheory
open CategoryTheory.MonoidalClosed
open RingedSpace.Module.Derived RingedSpace.ModuleDerived

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived.ProjectionFormula

end AlgebraicGeometry.Scheme.ModuleDerived.ProjectionFormula
