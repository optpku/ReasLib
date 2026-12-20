/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor.SpectralSequence
public import ReasLib.CategoryTheory.Monoidal.Tor
public import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Tactic.CrossRefAttribute

/-!
# The bounded Künneth spectral sequence

This leaf records the bounded spectral sequence whose page-two entries are sums of Tor groups of
the cohomology modules of two bounded derived objects.  Convergence uses the canonical
filtered-complex convergence predicate.

@stack 0H7Z
-/

@[expose] public section

open CategoryTheory.Limits
open scoped BigOperators DerivedTensorProduct ZeroObject

noncomputable section

universe u

namespace CategoryTheory

variable {R : Type u} [CommRing R]

local notation "ModR" => ModuleCat R
local notation "DbModR" => DerivedCategory.Bounded ModR
local notation "H" => DerivedCategory.homologyFunctor ModR

/-- The page-two entry
`⨁ i, Tor_(-p)^R(H^i(K), H^(q-i)(L))`, with zero entries for `p > 0`. -/
@[stacks 0H7Z "page-two entries"]
abbrev kunnethDerivedTensorPageTwo
    (K L : DbModR) (p q : ℤ) : ModR :=
  if _ : p ≤ 0 then
    ∐ fun i : ℤ ↦
      (((Tor ModR (Int.toNat (-p))).obj ((H i).obj K.obj)).obj
        ((H (q - i)).obj L.obj))
  else
    (0 : ModR)

namespace ConvergesToDerivedTensorCohomology

end ConvergesToDerivedTensorCohomology

namespace IsKunnethDerivedTensorSpectralSequence

end IsKunnethDerivedTensorSpectralSequence

end CategoryTheory
