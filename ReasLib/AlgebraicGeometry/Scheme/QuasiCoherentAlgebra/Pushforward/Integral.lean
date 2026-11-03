/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.Pushforward
public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# Integral pushforwards of structure sheaves

This file records when the pushforward of a structure sheaf is integral as a
quasi-coherent algebra over the target scheme.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

variable {X S : Scheme.{u}}

end AlgebraicGeometry.Scheme
