/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Homology

/-!
# Short-complex homology under change of scalars

This file specializes the generic homology-preservation API to short complexes of modules.
Restriction of scalars is always exact; extension of scalars is exact along a flat ring map.
@stack 063Q
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace ModuleCat

variable {R S : Type u} [CommRing R] [CommRing S]

namespace ExtendScalars

namespace HomologyComparison

/-- The concrete cokernel presentation of the outgoing differential of a short complex of
modules. -/
@[stacks 063Q "outgoing cokernel presentation for a short complex"]
abbrev outgoingCokernel (K : ShortComplex (ModuleCat R)) :=
  K.X₃ ⧸ LinearMap.range K.g.hom

end HomologyComparison

end ExtendScalars

/-- Flat extension of scalars commutes with the homology of a short complex. -/
@[stacks 03B8 "short-complex homology under flat extension of scalars",
  stacks 09PQ "short-complex homology under flat extension of scalars"]
noncomputable def extendScalarsShortComplexHomologyIso
    (f : R →+* S) (hf : f.Flat) (K : ShortComplex (ModuleCat R)) :
    (K.map (ModuleCat.extendScalars f)).homology ≅
      (ModuleCat.extendScalars f).obj K.homology :=
  K.mapHomologyIso (ModuleCat.ExtendScalars.exact f hf).obj

/-- Restriction of scalars commutes with the homology of a short complex. -/
@[stacks 03B8 "short-complex homology under restriction of scalars",
  stacks 09PQ "short-complex homology under restriction of scalars"]
noncomputable def restrictScalarsShortComplexHomologyIso
    (f : R →+* S) (K : ShortComplex (ModuleCat S)) :
    (K.map (ModuleCat.restrictScalars f)).homology ≅
      (ModuleCat.restrictScalars f).obj K.homology :=
  K.mapHomologyIso (ModuleCat.RestrictScalars.exact f).obj

end ModuleCat
