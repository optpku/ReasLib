/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import ReasLib.Algebra.Homology.CochainComplex.Cokernel
import Mathlib.Tactic.CrossRefAttribute

/-!
# Opcycles as differential cokernels

For integer cochain complexes, the canonical opcycles object in degree `n` and the cokernel of the
incoming differential are two colimit presentations of the same parallel pair.  This leaf exposes
their canonical comparison without specializing to modules, flatness, or Tor amplitude.
@stack 0653
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Stacks `0653`: the canonical opcycles object in degree `n` is the cokernel of the incoming differential into
that degree. -/
@[stacks 0653 "opcycles as a differential cokernel"]
noncomputable def opcyclesIsoCokernel
    (K : CochainComplex C ℤ) (n : ℤ) :
    K.opcycles n ≅ K.differentialCokernel n :=
  IsColimit.coconePointUniqueUpToIso
    (K.opcyclesIsCokernel (i := n - 1) (j := n) (CochainComplex.prev ℤ n))
    (colimit.isColimit (parallelPair (K.d (n - 1) n) 0))

end CochainComplex
