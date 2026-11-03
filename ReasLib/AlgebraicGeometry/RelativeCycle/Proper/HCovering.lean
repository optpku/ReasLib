/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RelativeCycle.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Cover.H

/-!
# Descent of properness of relative cycles along h coverings

Properness of a relative cycle over a locally Noetherian base can be checked
after base change along every member of an h covering.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry

open Scheme.Hom CyclesOnFibers

end AlgebraicGeometry
