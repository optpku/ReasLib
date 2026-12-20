/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.ClosedSubspace.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.IdealSubobject.Kernel
public import ReasLib.AlgebraicGeometry.Scheme.Immersion

/-!
# Ideal subobjects of schemes

Ideal-sheaf data, kernel ideals of morphisms, and module-sheaf views are
connected here without changing the canonical Mathlib owner of closed
subschemes.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry

namespace Scheme

/-- An ideal subobject of a scheme, inherited from its underlying ringed space. -/
@[stacks 01C2 "scheme ideal subobject"]
abbrev IdealSubobject (X : Scheme.{u}) : Type (u + 1) :=
  RingedSpace.IdealSubobject X.toRingedSpace

/-- The module sheaf represented by an ideal subobject of a scheme, kept in the underlying
ringed-space module presentation that owns the subobject and its arrow. -/
@[stacks 01C2 "scheme ideal subobject module"]
noncomputable abbrev IdealSubobject.toModule
    {X : Scheme.{u}} (I : IdealSubobject X) : RingedSpace.Modules X.toRingedSpace :=
  RingedSpace.IdealSubobject.toModule I

end Scheme

namespace Scheme.Hom

/-- The kernel ideal of a scheme morphism as a subobject of its target structure sheaf. -/
@[stacks 01C2 "scheme kernel ideal subobject"]
noncomputable abbrev kernelIdealSubobject {X Z : Scheme.{u}} (i : Z ⟶ X) :
    Scheme.IdealSubobject X :=
  RingedSpace.Hom.kernelIdealSubobject i.toShHom

end Scheme.Hom

namespace Scheme.IdealSheafData

variable {X : Scheme.{u}}

/-- The ideal subobject represented by ideal-sheaf data. -/
@[stacks 01C2 "ideal-sheaf data subobject"]
noncomputable abbrev toSubobject (I : X.IdealSheafData) : Scheme.IdealSubobject X :=
  Scheme.Hom.kernelIdealSubobject I.subschemeι

/-- The module sheaf represented by ideal-sheaf data, in the canonical ringed-space
presentation. -/
@[stacks 01C2 "ideal-sheaf data module"]
noncomputable abbrev toModule (I : X.IdealSheafData) :
    RingedSpace.Modules X.toRingedSpace :=
  I.toSubobject.toModule

/-- The module represented by `toSubobject` is canonically the kernel ideal sheaf. -/
@[stacks 01C2 "ideal-sheaf module comparison"]
noncomputable def toModuleIso (I : X.IdealSheafData) :
    I.toSubobject.toModule ≅ RingedSpace.Hom.kernelIdealSheaf I.subschemeι.toShHom :=
  RingedSpace.Hom.kernelIdealIso I.subschemeι.toShHom

end Scheme.IdealSheafData

namespace Scheme.Hom

end Scheme.Hom

end AlgebraicGeometry
