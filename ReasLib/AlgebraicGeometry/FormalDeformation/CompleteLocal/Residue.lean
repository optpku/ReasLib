/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Basic.Unique
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.Inclusion
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.Residue
public import ReasLib.AlgebraicGeometry.FormalDeformation.CompleteLocal

/-!
# Residue scalar structures of complete local algebras

The stored residue identification makes the residue field into an algebra over the
complete local algebra, compatibly with the base algebra structure.
-/

@[expose] public section

open CategoryTheory IsLocalRing

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace CompleteLocalAlgCat

/-- The carrier of a complete local algebra has its stored base algebra structure. -/
instance instAlgebraCarrier (R : CompleteLocalAlgCat Λ k) : Algebra Λ R.carrier :=
  R.algebra

/-- The carrier of a complete local algebra has its stored local-ring structure. -/
instance instIsLocalRingCarrier (R : CompleteLocalAlgCat Λ k) : IsLocalRing R.carrier :=
  R.isLocalRing

noncomputable section

/-- A residue-field identification makes `k` an algebra over the complete local algebra. -/
instance algebra_residue (R : CompleteLocalAlgCat Λ k) : Algebra R.carrier k :=
  (R.residueFieldIso.toAlgHom.toRingHom.comp (residue R.carrier)).toAlgebra

end

end CompleteLocalAlgCat
