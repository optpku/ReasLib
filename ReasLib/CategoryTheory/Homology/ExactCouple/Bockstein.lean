/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequence
public import ReasLib.CategoryTheory.Homology.ExactCouple.Derived
public import ReasLib.CategoryTheory.Homology.ShortComplex.Cycles
public import ReasLib.CategoryTheory.Homology.SpectralSequence.PageFiltration
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Bockstein Exact Couples

This module owns the exact couple and zero-based spectral sequence attached to a monomorphism of
one-object homological complexes.  It is independent of the textbook chapter in which the
construction first occurs.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open HomologicalComplex.HomologySequence
open scoped CategoryTheory SpectralSequence
open CategoryTheory.ExactCouple.Derived

noncomputable section

universe u v

namespace CategoryTheory
namespace HomologicalComplex.Bockstein

open ExactCouple

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {A : HomologicalComplex C (ComplexShape.refl PUnit.{1})}
variable (α : A ⟶ A)

/-- The quotient short complex `A ⟶ A ⟶ cokernel α` underlying a Bockstein exact couple. -/
@[stacks 011Z "quotient short complex"]
noncomputable abbrev quotientShortComplex :
    ShortComplex (HomologicalComplex C (ComplexShape.refl PUnit.{1})) :=
  ShortComplex.mk α (cokernel.π α) (cokernel.condition α)

/-- The connecting morphism in homology for the quotient short exact sequence. -/
@[stacks 011Z "Bockstein connecting morphism"]
noncomputable def connecting (h : (quotientShortComplex α).ShortExact) :
    HomologicalComplex.homology (cokernel α) PUnit.unit ⟶
      HomologicalComplex.homology A PUnit.unit :=
  h.δ PUnit.unit PUnit.unit rfl

namespace ExactCouple

end ExactCouple

namespace Page

end Page

section

variable (h : (quotientShortComplex α).ShortExact) (K : Construction C)

namespace ZeroPage

/-- The cycle subobject of the quotient differential object on the zeroth page. -/
@[stacks 011Z "zero-page cycles"]
noncomputable abbrev cycles :
    Subobject ((cokernel α).X PUnit.unit) :=
  kernelSubobject ((cokernel α).dFrom PUnit.unit)

end ZeroPage

namespace Cycle

end Cycle

namespace Boundary

end Boundary

end

end HomologicalComplex.Bockstein
end CategoryTheory
