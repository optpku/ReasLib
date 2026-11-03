/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ComplexChart.Modification
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ComplexChart.Modification.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ComplexChart.Modification.EtaFlattening.DecompositionIdeal
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ComplexChart.Modification.FiniteFreeLocus
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ComplexChart.Modification.LocallyFree.Bounded
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ComplexChart.Modification.Perfect
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ComplexChart.Modification.Proper

@[expose] public section

open AlgebraicGeometry CategoryTheory RingedSpace.ModuleDerived
open CochainComplex.BerthelotOgus.Int

open RingedSpace.ModuleDerived.Cohomology
open RingedSpace.IdealSheaf.Eta.Derived
open scoped AlgebraicGeometry nonZeroDivisors

noncomputable section

universe u

/- Lemma 38.43.14 (1): the effective Cartier divisor and perfect complex admit a proper
good-triple modification. -/

/- Lemma 38.43.14 (2): a good-triple modification is an isomorphism over the complement
of the divisor. -/

/- Lemma 38.43.14 (3): the modification is an isomorphism over the maximal open where the
cohomology of the original perfect complex is finite locally free. -/

/- Lemma 38.43.14 (4): the inverse-image divisor on the modification is effective Cartier. -/

/- Lemma 38.43.14 (5): the canonical derived eta-object on the modification is perfect. -/

/- Lemma 38.43.14 (6): on a source affine chart, the modification is the blowup in the
product of the degreewise determinantal ideals. -/

/- Lemma 38.43.14 (7): on a principal target chart, derived sections of the canonical
derived eta-object are isomorphic to the ring-level derived eta of the chart model. -/

/- Lemma 38.43.14 (8): one finitely presented flattening subscheme has finite locally free
derived eta-cohomology with the prescribed ranks, and on every principal affine chart its
ideal is the Berthelot–Ogus decomposition ideal. -/

/- Lemma 38.43.14 (9): if `M` has a locally bounded termwise finite locally free
representative, then its canonical derived eta-pullback has a globally bounded termwise finite
locally free representative. -/

