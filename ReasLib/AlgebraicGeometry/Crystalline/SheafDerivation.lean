/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.Base
public import ReasLib.AlgebraicGeometry.Crystalline.StructureSheaf

/-!
# Base and structure sheaf imports for crystalline sites

This module collects the prime-local divided-power base data and the imports
for the crystalline structure sheaf. The latter bring in the crystalline site
and pushforward of module sheaves along continuous functors.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Scheme.Crystalline

variable {p : ℕ} [Fact p.Prime] (B : Base.{u} p)

end AlgebraicGeometry.Scheme.Crystalline
