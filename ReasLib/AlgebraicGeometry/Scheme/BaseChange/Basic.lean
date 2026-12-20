/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# Basic scheme base change

This leaf owns the pullback of a module and of an indexed open family along
an arbitrary cartesian square of schemes. Affine and field-extension base
changes are special cases.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme

variable {X S S' : Scheme.{u}} {ι : Type v}

/-- The inverse-image family of opens on `X ×_S S'` obtained from an indexed family of opens on
`X`. -/
abbrev baseChangeOpenFamily
    (f : X ⟶ S) (g : S' ⟶ S) (U : ι → X.Opens) :
    ι → (pullback f g : Scheme.{u}).Opens :=
  fun i ↦ (Opens.map (pullback.fst f g).base).obj (U i)

namespace Modules

/-- The pullback of a scheme module along the first projection of an arbitrary scheme base
change. -/
abbrev baseChangeModule
    (f : X ⟶ S) (g : S' ⟶ S) (L : X.Modules) :
    (CategoryTheory.Limits.pullback f g : Scheme.{u}).Modules :=
  (Scheme.Modules.pullback (CategoryTheory.Limits.pullback.fst f g)).obj L

end Modules

end AlgebraicGeometry.Scheme
