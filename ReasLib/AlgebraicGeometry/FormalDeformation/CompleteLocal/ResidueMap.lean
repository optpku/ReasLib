/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Algebra.Tower
public import ReasLib.AlgebraicGeometry.FormalDeformation.CompleteLocal.Instances
public import ReasLib.AlgebraicGeometry.FormalDeformation.CompleteLocal.Residue

/-!
# Residue algebra maps of complete local algebras
-/

@[expose] public section

open IsLocalRing

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace CompleteLocalAlgCat

noncomputable section

/-- The canonical residue map `R.carrier →ₐ[Λ] k` of a completed local algebra. -/
def residueFieldHom (R : CompleteLocalAlgCat Λ k) : R.carrier →ₐ[Λ] k :=
  R.residueFieldIso.toAlgHom.comp
    (IsScalarTower.toAlgHom Λ R.carrier (ResidueField R.carrier))

end

end CompleteLocalAlgCat
