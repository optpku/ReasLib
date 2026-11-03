/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Normal
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Reduced
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Normal.Connected

/-!
# Proper geometrically normal schemes over a field

This file relates global sections, connectedness, irreducibility, and integrality for proper
geometrically normal schemes over a field.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.SchemeOverField

namespace geometricallyNormal

variable {k : Type u} [Field k]

end geometricallyNormal

end AlgebraicGeometry.SchemeOverField
