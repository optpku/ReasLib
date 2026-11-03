/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedPoints.Purity
public import ReasLib.AlgebraicGeometry.Scheme.Topology.Stalk

/-!
# Purity over spectra of stalks

Purity along a fibre controls relatively associated points lying over the spectrum of a stalk.
-/

@[expose] public section

open CategoryTheory Limits
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules
namespace IsPureAlong

variable {X S : Scheme.{u}}

end IsPureAlong
end AlgebraicGeometry.Scheme.Modules
