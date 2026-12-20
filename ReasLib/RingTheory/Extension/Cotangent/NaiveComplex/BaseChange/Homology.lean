/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.RingTheory.Extension.Cotangent.JacobiZariski
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.BaseChange
import Mathlib.Tactic.CrossRefAttribute

/-!
# Homology of naive cotangent base change

This leaf owns the canonical degree-zero and degree-minus-one maps attached to arbitrary base
change of a naive cotangent complex. The presentation-level chain map and homology maps are
explicit data; only their bijectivity and surjectivity properties remain proof obligations.

@stack 0FUZ
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

universe u

namespace Algebra.H1Cotangent

variable {R S R' : Type u}
variable [CommRing R] [CommRing S] [CommRing R'] [Algebra R S] [Algebra R R']

local notation "S'" => R' ⊗[R] S

-- Local instance justification (instance diamond): select both tensor-factor algebra structures
-- only for the source-facing pushout orientation used by the comparison maps.
attribute [local instance] Algebra.TensorProduct.leftAlgebra Algebra.TensorProduct.rightAlgebra

variable (R R' S)

/-- The source half of the degree-minus-one base-change map, from the tensorized cotangent
homology of `S/R` to the cotangent homology of `S'/R`. -/
@[stacks 0FUZ "source half of the H1 base-change comparison"]
noncomputable abbrev baseChangeSourceMap :
    S' ⊗[S] H1Cotangent R S →ₗ[S'] H1Cotangent R S' :=
  LinearMap.liftBaseChange S' (H1Cotangent.map R R S S')

/-- The canonical degree-minus-one base-change comparison
`S' ⊗[S] H1Cotangent R S → H1Cotangent R' S'`. -/
@[stacks 0FUZ "canonical H1 base-change comparison"]
noncomputable abbrev baseChangeComparison :
    S' ⊗[S] H1Cotangent R S →ₗ[S'] H1Cotangent R' S' :=
  (H1Cotangent.map R R' S' S').comp
    (baseChangeSourceMap (R := R) (R' := R') (S := S))

/-- The canonical degree-zero base-change comparison
`S' ⊗[S] Ω[S⁄R] → Ω[S'⁄R']`. -/
@[stacks 0FUZ "canonical H0 base-change comparison"]
noncomputable abbrev baseChangeDegreeZeroComparison :
    S' ⊗[S] Ω[S⁄R] →ₗ[S'] Ω[S'⁄R'] :=
  (KaehlerDifferential.map R R' S' S').comp
    (KaehlerDifferential.mapBaseChange R S S')

/- Proof strategy: expand the comparison as `KaehlerDifferential.map` after `mapBaseChange`; use
the universal property of the tensor-product pushout to identify it with the standard
Kähler-differential base-change equivalence, then take its injective and surjective components. -/

/- Proof strategy: choose a presentation of `S/R`, identify both first cotangent homology modules
with kernels of the presentation differentials, and apply the presentation-level surjectivity
theorem.  Transport through the canonical presentation-independence equivalences. -/

end Algebra.H1Cotangent

namespace Algebra.Presentation

variable {R S R' : Type u}
variable [CommRing R] [CommRing S] [CommRing R'] [Algebra R S] [Algebra R R']
variable {ι σ : Type u}

local notation "S'" => R' ⊗[R] S

-- Local instance justification (instance diamond): reuse both pushout algebra structures only in
-- this specialization of the owner-level comparison.
attribute [local instance] Algebra.TensorProduct.leftAlgebra Algebra.TensorProduct.rightAlgebra

/-- The degree-minus-one map induced by presentation base change, with the target identified by
the canonical presentation equivalence. -/
@[stacks 0FUZ "presentation-level H1 base-change comparison"]
noncomputable abbrev naiveCotangentBaseChangeH1Comparison (P : Presentation R S ι σ) :
    LinearMap.ker
        (LinearMap.baseChange S' P.toGenerators.toExtension.cotangentComplex) →ₗ[S']
      (P.baseChange R').toGenerators.toExtension.H1Cotangent :=
  ((P.baseChange R').toGenerators.equivH1Cotangent.symm).toLinearMap ∘ₗ
    H1Cotangent.map R R' S' S' ∘ₗ
      tensor_presentation_cotangent_h1_to_h1_cotangent S' P.toGenerators

/- Proof strategy: use the explicit base-changed presentation complex.  Lift an element of the
target kernel along the surjective relation-module base-change map, correct its differential using
the bijective degree-zero comparison, and transport through `equivH1Cotangent`. -/

end Algebra.Presentation
