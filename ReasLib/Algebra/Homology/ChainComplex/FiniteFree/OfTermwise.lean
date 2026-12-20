/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.ChainComplex.Bounded
public import ReasLib.Algebra.Homology.ChainComplex.FiniteFree.Basic

/-!
# Finite free coordinates from termwise data

This leaf turns a bounded termwise finite-free chain complex into the explicit
`FiniteFreeComplex` coordinate owner.  The chosen `Fin` coordinates are made
once here, so resolution and matrix arguments do not repeat noncanonical
basis choices locally.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits

noncomputable section

namespace FiniteFreeComplex

variable {R : Type u} [Ring R] [StrongRankCondition R]
variable {e : ℕ}

/-- Package a bounded termwise finite-free complex with the canonical finite-coordinate bases
coming from `Module.finBasis`. -/
@[stacks 00MS "finite-free complex from bounded termwise data"]
def ofBounded (F : ChainComplex (ModuleCat R) ℕ) [F.IsTermwiseFiniteFree]
    (hbound : ChainComplex.IsBoundedLE F e) : _root_.FiniteFreeComplex R e where
  toChainComplex := F
  isZero_toChainComplex_X := hbound
  rank i := Module.finrank R (F.X i)
  termIso i := (Module.finBasis R (F.X i)).equivFun.toModuleIso

namespace ofBounded

end ofBounded

end FiniteFreeComplex
