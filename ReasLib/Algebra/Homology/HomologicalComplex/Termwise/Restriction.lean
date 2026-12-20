/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.RingHom.Flat
public import ReasLib.Algebra.Module.Flat.Relative
public import ReasLib.Algebra.Category.ModuleCat.Flat
public import ReasLib.Algebra.Homology.HomologicalComplex.Flat
public import ReasLib.Algebra.Homology.HomologicalComplex.Restriction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Termwise properties after restriction of scalars

This leaf records relative termwise flatness along an explicit ring map.  The concrete restricted
complex is owned by `HomologicalComplex.Restriction`; algebra-specialized declarations here are
abbreviations at `algebraMap`.
@stack 0E1U
-/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory

namespace HomologicalComplex

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A]
variable {ι : Type w} {c : ComplexShape ι}

/-- Stacks `0E1U`: a complex of `A`-modules is termwise flat along `σ : R →+* A` when its restriction to
`R` is termwise flat. -/
@[stacks 0E1U "termwise flatness along a ring map"]
def IsTermwiseFlatAlong
    (K : HomologicalComplex (ModuleCat A) c) (σ : R →+* A) : Prop :=
  ∀ i : ι, Module.FlatAlong σ (K.X i)

/- Proof strategy: unfold `IsTermwiseFlatAlong`; the statement is the degreewise module-flatness
criterion for the restricted components. -/

namespace IsTermwiseFlatAlong

variable {σ : R →+* A} {K : HomologicalComplex (ModuleCat A) c}

/- Proof strategy: specialize `hK` at degree `i`. -/

end IsTermwiseFlatAlong

/-- Stacks `0E1U`: a complex of modules over an `R`-algebra is termwise flat over `R` when restriction along
`algebraMap R A` is termwise flat. -/
@[stacks 0E1U "termwise flatness over a base algebra"]
abbrev IsTermwiseFlatOver
    (R : Type u) [CommRing R] {A : Type v} [CommRing A] [Algebra R A]
    (K : HomologicalComplex (ModuleCat A) c) : Prop :=
  K.IsTermwiseFlatAlong (algebraMap R A)

namespace IsTermwiseFlat

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A]
variable {K : HomologicalComplex (ModuleCat A) c}

end IsTermwiseFlat

end HomologicalComplex

namespace HomologicalComplex

variable {R A : Type u} [CommRing R] [CommRing A]
variable {ι : Type w} {c : ComplexShape ι}

end HomologicalComplex

namespace CochainComplex

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A]

/-- Stacks `0E1U`: the integer cochain-complex specialization of relative termwise flatness along a ring map. -/
@[stacks 0E1U "cochain-complex relative termwise flatness"]
abbrev IsTermwiseFlatAlong
    (K : CochainComplex (ModuleCat A) ℤ) (σ : R →+* A) : Prop :=
  HomologicalComplex.IsTermwiseFlatAlong K σ

/-- Stacks `0E1U`: the integer cochain-complex specialization of termwise flatness over a base algebra. -/
@[stacks 0E1U "cochain-complex termwise flatness over a base"]
abbrev IsTermwiseFlatOver
    (R : Type u) [CommRing R] {A : Type v} [CommRing A] [Algebra R A]
    (K : CochainComplex (ModuleCat A) ℤ) : Prop :=
  HomologicalComplex.IsTermwiseFlatOver R K

end CochainComplex
