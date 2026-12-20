/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.RingTheory.Extension.Cotangent.Field.Cartier
public import ReasLib.Algebra.RingHom.ULift
public import ReasLib.RingTheory.CompleteIntersection.Local.RingHom
public import ReasLib.RingTheory.Extension.Cotangent.JacobiZariski
public import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cotangent comparison under a square of fields

This leaf owns the two canonical base-field comparison maps and the
kernel-cokernel Euler characteristic attached to a commutative square of field
extensions.

@stack 07E3
-/

@[expose] public section

open scoped KaehlerDifferential TensorProduct

noncomputable section

universe u v w x

namespace KaehlerDifferential

/-- The canonical comparison
`K' ⊗[K] Ω[K⁄k] ⟶ Ω[K'⁄k']` for a commutative square of field extensions. -/
@[stacks 07E3 "base-field comparison on differentials"]
noncomputable abbrev baseFieldComparison
    (k : Type u) (k' : Type v) (K : Type w) (K' : Type x)
    [Field k] [Field k'] [Field K] [Field K']
    [Algebra k k'] [Algebra k K] [Algebra k K'] [Algebra k' K'] [Algebra K K']
    [IsScalarTower k k' K'] [IsScalarTower k K K'] :
    K' ⊗[K] Ω[K⁄k] →ₗ[K'] Ω[K'⁄k'] :=
  (map k k' K' K').comp (mapBaseChange k K K')

end KaehlerDifferential

namespace Algebra.H1Cotangent

/-- The canonical comparison
`K' ⊗[K] H1Cotangent k K ⟶ H1Cotangent k' K'` for a commutative square
of field extensions. -/
@[stacks 07E3 "base-field comparison on first cotangent homology"]
noncomputable abbrev baseFieldComparison
    (k : Type u) (k' : Type v) (K : Type w) (K' : Type x)
    [Field k] [Field k'] [Field K] [Field K']
    [Algebra k k'] [Algebra k K] [Algebra k K'] [Algebra k' K'] [Algebra K K']
    [IsScalarTower k k' K'] [IsScalarTower k K K'] :
    K' ⊗[K] H1Cotangent k K →ₗ[K'] H1Cotangent k' K' :=
  (map k k' K' K').comp (LinearMap.liftBaseChange K' (map k k K K'))

end Algebra.H1Cotangent

namespace Algebra

end Algebra
