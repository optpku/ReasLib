/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.RingTheory.Flat.Basic
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Tactic.CrossRefAttribute
import ReasLib.Algebra.Homology.CochainComplex.Bounded
import ReasLib.Algebra.Homology.CochainComplex.Cokernel.Opcycles
import ReasLib.CategoryTheory.Monoidal.Flat.Exact
import ReasLib.CategoryTheory.DerivedCategory.Monoidal.FlatRepresentative.LowerBounded

/-!
# Finite flat resolutions of modules

@stack 066F

This file owns the elementary resolution presentation of a finite Tor-dimension bound.  The
derived Tor-amplitude predicate remains the canonical homological owner; the explicit resolution
predicate is its reusable module-theoretic presentation.
-/

@[expose] public section

open CategoryTheory

universe u

namespace CategoryTheory.ModuleCat

variable {R : Type u} [CommRing R]

/-- An `R`-module has a finite flat resolution of length at most `d`. -/
@[stacks 066F "finite flat resolution"]
def HasFiniteFlatResolutionLengthLE (M : ModuleCat R) : ℕ → Prop
  | 0 => Module.Flat R M
  | n + 1 =>
      ∃ (F : Fin (n + 2) → ModuleCat R),
        (∀ i, Module.Flat R (F i)) ∧
          ∃ (δ : (i : Fin (n + 1)) → F i.succ ⟶ F i.castSucc) (π : F 0 ⟶ M),
            Function.Surjective π ∧ Function.Exact (δ 0) π ∧
              (∀ i : Fin n, Function.Exact (δ i.succ) (δ i.castSucc)) ∧
                Function.Injective (δ (Fin.last n))

/- Proof strategy: unfold `HasFiniteFlatResolutionLengthLE` at zero. -/

/- Proof strategy: use the finite-interval flat representative theorem in one direction and
truncate a projective resolution at degree `-d`, applying the flat cutoff-cokernel criterion in
the other direction. -/

/- Proof strategy: apply the forward implication of
`hasTorDimensionLE_iff_hasFiniteFlatResolutionLengthLE`. -/

/- Proof strategy: apply the reverse implication of
`hasTorDimensionLE_iff_hasFiniteFlatResolutionLengthLE`. -/

/- Proof strategy: compose `hasTorDimensionLE_iff_hasFiniteFlatResolutionLengthLE` at zero with
`hasFiniteFlatResolutionLengthLE_zero_iff`. -/

end CategoryTheory.ModuleCat
