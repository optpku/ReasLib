/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.CompletelyDecomposed

/-!
# Envelopes of Schemes

This module defines envelope morphisms of schemes.
-/

@[expose] public section

open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

section

variable {Y X : Scheme.{u}}

/-- An envelope is a proper, completely decomposed morphism of schemes. -/
class IsEnvelope (f : Y ⟶ X) : Prop extends IsProper f, Scheme.Hom.CompletelyDecomposed f

namespace IsEnvelope

end IsEnvelope

end

end AlgebraicGeometry
