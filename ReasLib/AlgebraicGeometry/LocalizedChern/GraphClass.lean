/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LocalizedChern.Definedness
public import ReasLib.AlgebraicGeometry.LocalizedChern.GlobalProducer
public import ReasLib.AlgebraicGeometry.BivariantClass.PushforwardComp

/-!
# Graph deformation imports for localized Chern classes

This module combines the graph deformation and infinity-class setup with
the definedness interface for derived Chern classes. It also re-exports
the cartesian-square results used to compose and push forward bivariant
classes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.LocalizedChern

end AlgebraicGeometry.LocalizedChern
