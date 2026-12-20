/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Action.Limits
public import ReasLib.RepresentationTheory.CompletedGroupRing.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.ModuleRestrictionIso
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.FiniteFreeModuleResolution

/-!
# Group algebra scalars for linear group actions

For a group acting by left `R`-linear maps, a finitely supported group
algebra element acts by summing the translates of a vector with coefficients
on the left. The coefficient homomorphism embeds scalars at the group
identity. The group algebra is finite when the ring and group are finite.
These constructions allow noncommutative coefficient rings.
-/

@[expose] public section
open CategoryTheory
noncomputable section
universe u v

namespace NoncommGroupAlgebraModule
variable (R : Type u) [Ring R]
variable (G : Type v) [Group G]

/-- The representation carrier with its new group-algebra action. -/
def Carrier (M : Action (ModuleCat.{max u v} R) G) := M.V

instance carrier_addCommGroup (M : Action (ModuleCat.{max u v} R) G) : AddCommGroup (Carrier R G M) :=
  inferInstanceAs (AddCommGroup M.V)

/-- Finite group-algebra sums act by LEFT coefficients and the specified group action. -/
def scalar (M : Action (ModuleCat.{max u v} R) G) (r : MonoidAlgebra R G) (m : Carrier R G M) :
    Carrier R G M := r.coeff.sum (fun g a ↦ a • (M.ρ g).asHom.hom m)

/-- The actual noncommutative coefficient inclusion. -/
abbrev scalarHom : R →+* MonoidAlgebra R G := MonoidAlgebra.singleOneRingHom

/-- Finiteness of a group algebra is used only for a genuinely finite group. -/
theorem ring_finite [Finite R] [Finite G] : Finite (MonoidAlgebra R G) :=
  Finite.of_injective (fun x : MonoidAlgebra R G ↦ (x.coeff : G → R))
    (DFunLike.coe_injective.comp MonoidAlgebra.coeff_injective)

end NoncommGroupAlgebraModule
