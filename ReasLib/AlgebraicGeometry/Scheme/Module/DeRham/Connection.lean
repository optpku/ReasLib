/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
-/

module
public import ReasLib.AlgebraicGeometry.Scheme.Module.DeRham.Terms
public import ReasLib.AlgebraicGeometry.Scheme.Module.Differentials.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.AffineSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.DerivedSections
public import ReasLib.AlgebraicGeometry.Scheme.Sheaf.AffineBasis
public import ReasLib.RingTheory.Kaehler.DeRham.Connection
public import ReasLib.RingTheory.Kaehler.DeRham
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent
public import ReasLib.LinearAlgebra.ExteriorPower.FormWedge
public import ReasLib.AlgebraicGeometry.Scheme.Differentials.OpenSubset
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derivation.Affine
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Topology.Sheaves.Functors

/-!
# Exterior multiplication on affine charts

For a scheme `Y` over `Spec A` and an affine open `U` in `Y`, this file defines
left wedge multiplication on exterior powers of the relative one-forms on
`U`. Wedge multiplication by a one-form or a two-form raises the degree by
one or two, respectively. Both operations are bilinear over `Γ(Y, U)`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.Scheme.Modules.DeRham

section SheafDeRham

variable {A : Type u} [CommRing A]
variable {Y : Scheme.{u}} (f : Y ⟶ Spec (.of A))
variable (M : Y.Modules)
variable (hcoh : M.IsCoherent)

variable (U : Y.affineOpens)

/-- Actual exterior multiplication by a relative one-form on an affine chart. -/
noncomputable def affineLeftWedge (k : ℕ) :
    Γ(oneForms f, U.1) →ₗ[Γ(Y, U.1)]
      exteriorPower.form Γ(Y, U.1) Γ(oneForms f, U.1) k →ₗ[Γ(Y, U.1)]
      exteriorPower.form Γ(Y, U.1) Γ(oneForms f, U.1) (k + 1) :=
  (Nat.add_comm 1 k) ▸ CrystallineFormWedge.wedge Γ(Y, U.1) Γ(oneForms f, U.1) 1 k

/-- Actual exterior multiplication by a relative two-form on an affine chart. -/
noncomputable def affineLeftWedgeTwo (k : ℕ) :
    exteriorPower.form Γ(Y, U.1) Γ(oneForms f, U.1) 2 →ₗ[Γ(Y, U.1)]
      exteriorPower.form Γ(Y, U.1) Γ(oneForms f, U.1) k →ₗ[Γ(Y, U.1)]
      exteriorPower.form Γ(Y, U.1) Γ(oneForms f, U.1) (k + 2) :=
  (Nat.add_comm 2 k) ▸ CrystallineFormWedge.wedge Γ(Y, U.1) Γ(oneForms f, U.1) 2 k

end SheafDeRham
end AlgebraicGeometry.Scheme.Modules.DeRham
