/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor.SpectralSequence
public import ReasLib.CategoryTheory.Homology.ChainShift
public import ReasLib.CategoryTheory.Monoidal.Tor
public import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Tactic.CrossRefAttribute

/-!
# Tor spectral sequences for a bounded-below chain complex

This leaf records the two Tor spectral sequences obtained by tensoring a bounded-below chain
complex with a module.  It uses homological indexing on the public page formulas while retaining
the canonical cohomological spectral-sequence owner underneath.

@stack 061Z
-/

@[expose] public section

open CategoryTheory
open scoped DerivedTensorProduct

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.TorSpectralSequence

variable {R : Type u} [CommRing R]

local notation "ModR" => ModuleCat R
local notation "H" => DerivedCategory.homologyFunctor ModR
local notation "single₀" => DerivedCategory.singleFunctor ModR (0 : ℤ)

/-- The cochain view of a homologically indexed chain complex. -/
@[stacks 061Z "cochain view used by the Tor spectral sequences"]
abbrev cochainView (K : ChainComplex ModR ℤ) : CochainComplex ModR ℤ :=
  (ChainComplex.chainToCochain ModR).obj K

/-- A chain complex is bounded below when its cochain view vanishes in sufficiently positive
degrees. -/
@[stacks 061Z "bounded-below condition for the Tor spectral sequences"]
def IsBoundedBelow (K : ChainComplex ModR ℤ) : Prop :=
  ∃ n : ℤ, (cochainView K).IsStrictlyLE n

namespace IsBoundedBelow

/-- The source-semantic specification of boundedness below. -/
theorem spec {K : ChainComplex ModR ℤ} :
    IsBoundedBelow K ↔ ∃ n : ℤ, (cochainView K).IsStrictlyLE n := Iff.rfl

end IsBoundedBelow

/-- The first spectral sequence's homologically indexed page-two entry
`Tor_j^R(H_i(K), M)`. -/
@[stacks 061Z "page-two term of the homology-first Tor spectral sequence"]
abbrev firstPageTwo (K : ChainComplex ModR ℤ) (M : ModR) (i : ℤ) (j : ℕ) : ModR :=
  ((Tor ModR j).obj (K.homology i)).obj M

/-- The cohomological page-two entry corresponding to homological bidegree `(i,j)`. -/
@[stacks 061Z "cohomologically indexed page-two Tor term"]
abbrev firstPageTwoObject
    (E : CohomologicalSpectralSequence ModR 0) (i : ℤ) (j : ℕ) : ModR :=
  (E.page 2).X (-(j : ℤ), -i)

/-- The second spectral sequence's homologically indexed page-one entry `Tor_j^R(K_i, M)`. -/
@[stacks 061Z "page-one term of the terms-first Tor spectral sequence"]
abbrev secondPageOne (K : ChainComplex ModR ℤ) (M : ModR) (i : ℤ) (j : ℕ) : ModR :=
  ((Tor ModR j).obj (K.X i)).obj M

/-- The cohomological page-one entry corresponding to homological bidegree `(i,j)`. -/
@[stacks 061Z "cohomologically indexed page-one Tor term"]
abbrev secondPageOneObject
    (E : CohomologicalSpectralSequence ModR 0) (i : ℤ) (j : ℕ) : ModR :=
  (E.page 1).X (-i, -(j : ℤ))

/-- The map on `Tor_j^R(-,M)` induced by the chain differential `K_i ⟶ K_(i-1)`. -/
@[stacks 061Z "page-one differential map of the terms-first Tor spectral sequence"]
abbrev secondPageOneMap
    (K : ChainComplex ModR ℤ) (M : ModR) (i : ℤ) (j : ℕ) :
    secondPageOne K M i j ⟶ secondPageOne K M (i - 1) j :=
  ((Tor ModR j).map (K.d i (i - 1))).app M

namespace ConvergesTo

end ConvergesTo

namespace IsFirst

end IsFirst

namespace IsSecond

end IsSecond

end CategoryTheory.DerivedCategory.TorSpectralSequence
