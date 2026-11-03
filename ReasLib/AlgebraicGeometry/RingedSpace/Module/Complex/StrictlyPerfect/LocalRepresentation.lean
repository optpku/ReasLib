/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Complex.StrictlyPerfect.LocalHomotopy
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Derived
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Local representatives of derived morphisms on ringed spaces

This leaf is the open-subspace facade for the bundled ringed-site representation API.  The
comparison square is packaged once as `IsRepresentedOn`; point-neighborhood and null-homotopy
views are separate projections, so downstream arguments do not repeat the four comparison terms.
-/

open AlgebraicGeometry
open CategoryTheory
open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.CochainComplex

variable {X : RingedSpace.{u}}

namespace IsStrictlyPerfect

namespace Representation

end Representation

namespace NullHomotopy

end NullHomotopy

end IsStrictlyPerfect

end AlgebraicGeometry.RingedSpace.CochainComplex
