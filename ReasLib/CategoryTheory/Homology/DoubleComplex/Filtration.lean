/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Order.Hom.Basic
public import ReasLib.CategoryTheory.Filtration.Complex.Finite
public import ReasLib.CategoryTheory.Homology.DoubleComplex.Support
public import ReasLib.CategoryTheory.Homology.DoubleComplex.Total.Support

/-!
# Filtrations on the Total Complex of a Double Complex

This file constructs the two standard decreasing filtrations on the total complex of a
cohomological double complex.  The filtration stages are explicit images of cutoff endomorphisms,
so the resulting filtered complexes are reusable independently of any chosen associated spectral
sequence.

The association between a filtered complex and a spectral sequence remains an explicit
proposition.  It is therefore passed to convergence results as data rather than installed as a
typeclass instance.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape

noncomputable section

universe u v w₁ w₂ w

namespace HomologicalComplex₂

section FilteredTotal

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable (K : HomologicalComplex₂ C (up ℤ) (up ℤ)) [K.HasTotal (up ℤ)]

section Axis

/-- The endomorphism retaining bidegrees above an integer-valued monotone axis cutoff. -/
@[stacks 0130 "axis cutoff on a filtered total complex"]
noncomputable abbrev Total.Filtration.cutoff (axis : ℤ × ℤ →o ℤ) (n p : ℤ) :
    (K.total (up ℤ)).X n ⟶ (K.total (up ℤ)).X n :=
  Total.Support.cutoff K (fun ij ↦ p ≤ axis ij) n

section HasImages

variable [HasImages C]

/-- The image subobject at an integer axis cutoff. -/
@[stacks 0130 "axis stage of a filtered total complex"]
noncomputable abbrev Total.Filtration.stage (axis : ℤ × ℤ →o ℤ) (n p : ℤ) :
    Subobject ((K.total (up ℤ)).X n) :=
  Total.Support.stage K (fun ij ↦ p ≤ axis ij) n

end HasImages

end Axis

section AxisComplex

variable [HasImages C]

end AxisComplex

/-- The endomorphism of total degree `n` that retains exactly the summands whose horizontal
degree is at least `p`. -/
noncomputable abbrev First.Filtration.cutoff (n p : ℤ) :
    (K.total (up ℤ)).X n ⟶ (K.total (up ℤ)).X n :=
  Total.Filtration.cutoff K OrderHom.fst n p

/-- The endomorphism of total degree `n` that retains exactly the summands whose vertical degree
is at least `p`. -/
noncomputable abbrev Second.Filtration.cutoff (n p : ℤ) :
    (K.total (up ℤ)).X n ⟶ (K.total (up ℤ)).X n :=
  Total.Filtration.cutoff K OrderHom.snd n p

section HasImages

variable [HasImages C]

/-- The `p`-th stage of the first filtration on total degree `n`, obtained by retaining horizontal
indices at least `p`. -/
noncomputable abbrev First.Filtration.stage
    (n p : ℤ) :
    Subobject ((K.total (up ℤ)).X n) :=
  Total.Filtration.stage K OrderHom.fst n p

/-- The `p`-th stage of the second filtration on total degree `n`, obtained by retaining vertical
indices at least `p`. -/
noncomputable abbrev Second.Filtration.stage
    (n p : ℤ) :
    Subobject ((K.total (up ℤ)).X n) :=
  Total.Filtration.stage K OrderHom.snd n p

end HasImages

end FilteredTotal

section FilteredTotalMaps

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasImages C]
variable {K L M : HomologicalComplex₂ C (up ℤ) (up ℤ)}
variable [K.HasTotal (up ℤ)] [L.HasTotal (up ℤ)] [M.HasTotal (up ℤ)]

namespace Total.Filtration.Map

end Total.Filtration.Map

end FilteredTotalMaps

namespace Total.Filtration

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasImages C]
variable {K : HomologicalComplex₂ C (up ℤ) (up ℤ)} [K.HasTotal (up ℤ)]

end Total.Filtration

namespace AntidiagonalSupport.Finite

section FiniteFiltrations

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasImages C]
variable {K : HomologicalComplex₂ C (up ℤ) (up ℤ)} [K.HasTotal (up ℤ)]

end FiniteFiltrations

end AntidiagonalSupport.Finite

end HomologicalComplex₂
