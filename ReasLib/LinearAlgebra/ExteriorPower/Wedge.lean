/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.LinearAlgebra.ExteriorPower.FormWedge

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
