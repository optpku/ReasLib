/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Coherent

/-!
# Structure sheaves of projective closed subschemes

For a closed subscheme of standard projective space over a field,
`pushforwardStructureSheaf` gives its structure sheaf as a module on the ambient
projective space. It is the pushforward of the unit module along the closed
immersion determined by the ideal sheaf data.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.ProjectiveSpace

/-- The pushforward of the structure sheaf of a closed subscheme of standard projective
space, viewed as a module on the ambient projective space. -/
noncomputable abbrev pushforwardStructureSheaf
    (k : Type u) [Field k] (n : ℕ) (C : (scheme k n).IdealSheafData) :
    (scheme k n).Modules :=
  (Scheme.Modules.pushforward C.subschemeι).obj
    (SheafOfModules.unit C.subscheme.ringCatSheaf : C.subscheme.Modules)

/-- The ambient structure-sheaf module is the pushforward of the unit module on the
closed subscheme. -/
theorem pushforwardStructureSheaf_spec
    (k : Type u) [Field k] (n : ℕ) (C : (scheme k n).IdealSheafData) :
    pushforwardStructureSheaf k n C =
      (Scheme.Modules.pushforward C.subschemeι).obj
        (SheafOfModules.unit C.subscheme.ringCatSheaf : C.subscheme.Modules) := rfl

end AlgebraicGeometry.ProjectiveSpace
