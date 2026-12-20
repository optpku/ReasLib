/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.LinearAlgebra.ExteriorPower.FormWedge

/-!
# Exterior multiplication of forms

The module defines pure exterior forms from tuples of module elements. In degree zero
the empty tuple gives the scalar unit, in degree one a singleton gives its sole
entry, and in higher degrees the tuple gives the usual exterior power generator.

The wedge product is bilinear and sends two pure forms to the form of their
concatenated tuples. The result is indexed by the sum of their degrees.
-/

@[expose] public section

universe u

namespace exteriorPower.form

variable (B : Type u) [CommRing B]

/-- A pure exterior form, including the degree-zero and degree-one conventions. -/
def pureForm {Ω : Type u} [AddCommGroup Ω] [Module B Ω] :
    (degree : ℕ) → (Fin degree → Ω) → exteriorPower.form B Ω degree
  | 0 => fun _ ↦ (1 : B)
  | 1 => fun entries ↦ entries 0
  | degree + 2 => exteriorPower.ιMulti B (degree + 2)

/-- Exterior multiplication is concatenation of pure exterior generators. -/
noncomputable def wedge {Ω : Type u} [AddCommGroup Ω] [Module B Ω]
    (left right : ℕ) : exteriorPower.form B Ω left →ₗ[B]
      exteriorPower.form B Ω right →ₗ[B] exteriorPower.form B Ω (right + left) :=
  (Nat.add_comm left right) ▸ CrystallineFormWedge.wedge B Ω left right

end exteriorPower.form

end
