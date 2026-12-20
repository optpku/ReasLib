/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Determinant.Composition
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.Tactic.CrossRefAttribute

/-!
# Canonical determinant elements of rank-zero two-term complexes

The canonical element is the restriction of the exterior-algebra map induced by the differential
to the determinant submodules in degrees `-1` and `0`.  Admissible maps preserve rank zero and
carry these elements through the covariant determinant equivalence.

@stack 0FJJ
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Module.Determinant

universe u

namespace CochainComplex.Determinant

variable {R : Type u} [CommRing R]

local notation "Cpx" => CochainComplex (ModuleCat R) ℤ

/-- A two-term cochain complex has rank zero when its terms in degrees `-1` and `0` have the same
local rank at every prime of the base ring. -/
@[stacks 0FJJ "rank-zero two-term complex"]
def IsRankZero (K : Cpx)
    [K.IsStrictlyGE (-1)] [K.IsStrictlyLE 0] : Prop :=
  ∀ p : PrimeSpectrum R, Module.rankAtStalk (K.X (-1)) p = Module.rankAtStalk (K.X 0) p

-- Proof strategy: localize at each prime, use `hK` to identify the two local
-- ranks, and apply the top-exterior-power characterization of the determinant
-- submodule to the localized differential map.

-- Proof strategy: unfold `canonical` and reduce the coercions through
-- `LinearMap.codRestrict`, `LinearMap.comp`, and `Module.Determinant.ι`.

-- Proof strategy: at each prime, use the two surjective component maps to write
-- the source ranks as kernel rank plus target rank.  Transport the kernel ranks
-- across the localized bijective `kernelDifferential`, then apply `hL`.

-- Proof strategy: expand `map` and `canonical`, apply
-- `Module.Determinant.tensorIsoOfExact_spec` to both kernel rows, and use the
-- determinant map of `kernelDifferential`; verify the resulting equality on
-- exterior generators and extend across the determinant submodules.

-- Proof strategy: rewrite the inverse of `equiv a ha` with
-- `equiv_symm_toLinearMap`, apply `map_canonical`, and cancel the linear
-- equivalence.

end CochainComplex.Determinant

end
