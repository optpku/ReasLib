/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.Algebra.Field.ZMod
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.ExtensionByZero.Basic
public import ReasLib.Algebra.Homology.DerivedCategory.Adjunction
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Derived

/-!
# Extension by zero of `𝒪_{D(2)}` on `Spec ℤ`

On `Spec ℤ`, the extension by zero of `𝒪_{D(2)}` has a nonzero stalk at the generic point
and a zero stalk at the closed point `(2)`, which is a specialization of the generic point.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace AlgebraicGeometry.DTwoModule

/-- The generic point of `Spec ℤ`. -/
def generic : (Spec (.of ℤ)) :=
  genericPoint (Spec (.of ℤ))

/-- The closed point `(2)` of `Spec ℤ`. -/
def two : (Spec (.of ℤ)) :=
  (Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod 2)))) default

/-- The basic open `D(2) ⊆ Spec ℤ`. -/
def dTwo : (Spec (.of ℤ)).Opens :=
  (Spec (.of ℤ)).basicOpen (2 : Γ((Spec (.of ℤ)), ⊤))

end AlgebraicGeometry.DTwoModule
