/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Adjunction
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.Derived
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived-to-underived base change for naive cotangent complexes

@stack 0FUY

The canonical cochain counit compares derived extension of scalars with termwise extension of
scalars.  For a two-term naive cotangent complex, this comparison becomes an isomorphism after
lower truncation at degree `-1`.
-/

@[expose] public section

noncomputable section

open CategoryTheory ComplexShape DerivedCategory.TStructure
open scoped DerivedTensorWithAlgebra NaiveCotangent

universe u

namespace Algebra.NaiveCotangent.DerivedBaseChange

variable {R S S' : Type u} [CommRing R] [CommRing S] [CommRing S']
variable [Algebra R S] [Algebra S S']
variable {ι κ : Type u}

/-- The cochain-level scalar extension used by the derived-to-underived comparison. -/
@[stacks 0FUY "cochain scalar extension"]
noncomputable abbrev scalarExtendedCochain (σ : S →+* S') :
    CochainComplex (ModuleCat S) ℤ ⥤ CochainComplex (ModuleCat S') ℤ :=
  (ModuleCat.extendScalars σ).mapHomologicalComplex (up ℤ)

/- Proof strategy: strict support is preserved degreewise by `ModuleCat.extendScalars`; apply the
canonical `DerivedCategory.Q` support lemma to the scalar-extended complex and rewrite the bound
with `hP`. -/

/- Proof strategy: apply `targetIsGE` to the canonical self-presentation of the naive cotangent
complex, using its strict concentration in cochain degrees `-1` and `0`. -/

/- Proof strategy: identify `selfTruncGEComparison` with truncation of
`ModuleCat.derivedExtensionComplexCounit`.  The cone of the counit has no cohomology in degrees
`≥ -1` for the two-term self-presentation, so the t-structure truncation criterion makes the
comparison an isomorphism. -/

/- Proof strategy: apply `targetIsGE`; the presentation-level naive cotangent complex is strictly
supported in degrees `-1` and `0`, and extension along `embeddingDownNat` preserves that support. -/

/- Proof strategy: repeat the counit-cone argument for the chosen presentation.  Use the explicit
two-term presentation model to show that the cone is below degree `-1`, then invoke the
t-structure truncation isomorphism criterion. -/

end Algebra.NaiveCotangent.DerivedBaseChange
