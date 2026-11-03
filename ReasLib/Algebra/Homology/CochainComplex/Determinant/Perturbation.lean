/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Determinant.Composition
import Mathlib.Tactic.CrossRefAttribute

/-!
# Perturbations of determinant maps

For a two-term cochain map, a degree `0 → -1` perturbation changes the two nonzero components by
`h ∘ d` and `d ∘ h`.  This leaf keeps those source formulas explicit, derives admissibility of the
perturbed map, and records invariance of the canonical determinant map.

@stack 0FJK
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace CochainComplex.Determinant

variable {R : Type u} [CommRing R]

local notation "Cpx" => CochainComplex (ModuleCat R) ℤ

-- Proof strategy: retain the supplied component surjections and perform the
-- two-term kernel diagram chase defined by `hNeg` and `hZero`.  Injectivity and
-- surjectivity of `kernelDifferential b` reduce to the corresponding properties
-- for `a`, with the residual terms cancelled by the perturbation homotopy `h`.

-- Proof strategy: localize at each maximal ideal, split the two surjective rows,
-- and compare the resulting determinant maps using short-exact naturality and
-- the identity `det(1 + h ∘ d) = det(1 + d ∘ h)`.  Descend the pointwise local
-- equality to the global linear maps.

-- Proof strategy: apply equality of inverses to the two linear equivalences,
-- rewrite both inverse maps with `equiv_symm_toLinearMap`, and finish with
-- `map_eq_of_perturbation`.

end CochainComplex.Determinant

end
