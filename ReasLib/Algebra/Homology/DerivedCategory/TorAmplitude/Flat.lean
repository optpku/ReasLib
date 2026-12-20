/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.FlatResolution
public import ReasLib.Algebra.Homology.CochainComplex.Bounded
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Tactic.CrossRefAttribute

/-!
# Flat derived modules in one degree

This leaf separates the intrinsic flat-degree predicate from the source-facing
existential packaging and records the module-category upper Tor-amplitude
bridge.
@stack 0H85
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory

variable {R : Type u} [CommRing R]

/-- The object property of being isomorphic to a flat `R`-module placed in
degree `n`. -/
@[stacks 0H85 "flat module in one derived degree"]
def flatInDegree (n : ℤ) : ObjectProperty (DerivedCategory (ModuleCat R)) :=
  fun K ↦ ∃ N : ModuleCat R, Module.Flat R N ∧
    IsIsomorphic K ((DerivedCategory.singleFunctor (ModuleCat R) n).obj N)

/-- Object-level spelling of membership in the flat-degree property. -/
@[stacks 0H85 "flat module in one derived degree, object-level spelling"]
abbrev IsFlatInDegree (K : DerivedCategory (ModuleCat R)) (n : ℤ) : Prop :=
  flatInDegree n K

/- Proof strategy: transport the module-and-isomorphism witness through the supplied derived
isomorphism, composing it with the witness isomorphism in `flatInDegree`. -/

/- Proof strategy: test the Tor-amplitude condition on the tensor unit for the forward
implication; for the converse use right t-exactness of derived tensor with a degree-zero
module together with the upper bound on `K`. -/

/- Proof strategy: use the equal lower and upper bounds to identify `K` with its only nonzero
homology module placed in degree `n`; the remaining Tor-amplitude condition is precisely
flatness of that homology module.  Conversely tensor the displayed flat single-degree model. -/

/- Proof strategy: apply the reverse implication of `hasTorAmplitudeLE_iff_isLE`. -/

/- Proof strategy: apply the forward implication of `hasTorAmplitudeLE_iff_isLE`. -/

/- Proof strategy: apply the forward implication of
`hasTorAmplitudeIn_self_iff_isFlatInDegree`. -/

/- Proof strategy: apply the reverse implication of
`hasTorAmplitudeIn_self_iff_isFlatInDegree`. -/

end CategoryTheory.DerivedCategory
