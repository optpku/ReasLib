/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup.Pointwise
public import ReasLib.AlgebraicGeometry.MilnorK.Coniveau

/-!
# Locally finite Milnor complexes

Locally finite families of residue-field Milnor classes in degrees two, one, and zero
form a complex with the tame-symbol and principal-divisor boundaries.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Function Set Topology
open MilnorK.Coniveau

noncomputable section

universe u

namespace AlgebraicGeometry.ChowGroup.Pointwise

variable {X : Scheme.{u}}

/-- The unrestricted product of degree-two Milnor K-groups of residue fields of
points of dimension `k`. -/
abbrev degreeTwoCoefficients (d : X → ℤ) (k : ℤ) : Type u :=
  (x : {x : X // d x = k}) → MilnorK.Group 2 (X.residueField x.1)

/-- A family of `K₂ᴹ` coefficients is locally finite when every quasi-compact open of `X`
meets only finitely many nonzero terms. -/
def IsDegreeTwoLocallyFinite {d : X → ℤ} {k : ℤ} (n : degreeTwoCoefficients d k) : Prop :=
  ∀ U : X.Opens, IsCompact (U : Set X) → {x | x.1 ∈ U ∧ n x ≠ 0}.Finite

variable [IsLocallyNoetherian X]
variable (d : X → ℤ) [IsDimensionFunction d] (k : ℤ)

end AlgebraicGeometry.ChowGroup.Pointwise

namespace AlgebraicGeometry.ChowGroup

end AlgebraicGeometry.ChowGroup
