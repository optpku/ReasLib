/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Cover.Fpqc.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.Cover.Fpqc.Refinement
public import ReasLib.AlgebraicGeometry.Scheme.Cover.V.Standard
public import ReasLib.AlgebraicGeometry.Scheme.Cover.V.Stability

/-!
# Comparison maps into valuative covering families

The common geometric cover notions used by the project each induce a `V`
covering family.  Keeping these bridges together lets later site and sheaf
arguments import one neutral comparison leaf.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace AlgebraicGeometry

variable {T : Scheme.{u}} {ι : Type v}

end AlgebraicGeometry
