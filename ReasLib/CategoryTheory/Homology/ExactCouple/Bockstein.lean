/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
-/

module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequence
public import ReasLib.CategoryTheory.Homology.ExactCouple.PageFiltration

/-! # The Bockstein exact couple

The homology sequence of a short exact sequence given by a monomorphism and its
cokernel yields an exact couple. Its first differential is the connecting morphism
followed by the quotient map on homology.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v

namespace CategoryTheory
namespace HomologicalComplex.Bockstein

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {A : HomologicalComplex C (ComplexShape.refl Unit)}
variable (α : A ⟶ A)

/-- The quotient short complex `A ⟶ A ⟶ cokernel α` underlying a Bockstein exact couple. -/
@[stacks 011Z "quotient short complex"]
noncomputable abbrev quotientShortComplex :
    ShortComplex (HomologicalComplex C (ComplexShape.refl Unit)) :=
  ShortComplex.mk α (cokernel.π α) (cokernel.condition α)

/-- The connecting morphism in homology for the quotient short exact sequence. -/
@[stacks 011Z "Bockstein connecting morphism"]
noncomputable def connecting (h : (quotientShortComplex α).ShortExact) :
    HomologicalComplex.homology (cokernel α) () ⟶
      HomologicalComplex.homology A () :=
  h.δ () () rfl

/-- The Bockstein exact couple of a monomorphism of differential objects. -/
@[stacks 011Z "Bockstein exact couple"]
noncomputable def exactCouple (h : (quotientShortComplex α).ShortExact) : ExactCouple C where
  A := A.homology ()
  E := (cokernel α).homology ()
  α := End.of (HomologicalComplex.homologyMap α ())
  f := connecting α h
  g := HomologicalComplex.homologyMap (cokernel.π α) ()
  α_g := by
    change HomologicalComplex.homologyMap α () ≫ HomologicalComplex.homologyMap _ () = _
    rw [← HomologicalComplex.homologyMap_comp, cokernel.condition, HomologicalComplex.homologyMap_zero]
  g_f := h.comp_δ () () rfl
  f_α := h.δ_comp () () rfl
  exact_α := h.homology_exact₂ ()
  exact_g := h.homology_exact₃ () () rfl
  exact_f := h.homology_exact₁ () () rfl

/-- The first page of the Bockstein spectral sequence is the homology of the quotient. -/
noncomputable def pageOneIso (h : (quotientShortComplex α).ShortExact) :
    (exactCouple α h).spectralSequence.X 1 ≅ (cokernel α).homology () :=
  (exactCouple α h).spectralSequenceXOneIso

namespace ZeroPage

/-- The cycle subobject of the quotient differential object on the zeroth page. -/
@[stacks 011Z "zero-page cycles"]
noncomputable abbrev cycles :
    Subobject ((cokernel α).X ()) :=
  kernelSubobject ((cokernel α).dFrom ())

end ZeroPage

end HomologicalComplex.Bockstein
end CategoryTheory
