/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.LinearAlgebra.Matrix.MinorIdeal.Basic

/-!
# Rank minor ideals of coordinate linear maps

This leaf packages the exterior rank of a map between standard finite free
modules and the determinantal ideal at that rank.
-/

@[expose] public section

universe u

open Matrix exteriorPower

namespace LinearMap

section

variable {R : Type u} [CommRing R] {m n : ℕ}

/-- Definition 10.102.5: the exterior rank of a coordinate linear map is the largest exterior
power on which it is nonzero. -/
@[stacks 00MV "exterior rank"]
noncomputable def exteriorRank (φ : (Fin m → R) →ₗ[R] (Fin n → R)) : ℕ :=
  letI : DecidablePred fun r ↦ exteriorPower.map r φ ≠ 0 := Classical.decPred _
  Nat.findGreatest (fun r ↦ exteriorPower.map r φ ≠ 0) (min m n)

/-- Definition 10.102.5: the rank-minor ideal of a coordinate linear map. -/
@[stacks 00MV "rank minor ideals"]
noncomputable def rankMinorIdeal (φ : (Fin m → R) →ₗ[R] (Fin n → R)) : Ideal R :=
  Matrix.minorIdeal (exteriorRank φ) <|
    LinearMap.toMatrix (Pi.basisFun R (Fin m)) (Pi.basisFun R (Fin n)) φ

/-! Textbook notation for the rank-minor ideal. -/
notation:max "I(" φ ")" => LinearMap.rankMinorIdeal φ

end

end LinearMap
