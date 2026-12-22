/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Graded.Shift
public import ReasLib.Algebra.Module.Graded.NatToInt
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Sheafification.Tensor
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Module.Associated.ShiftedSections
public import ReasLib.Algebra.Module.Graded.Left.Category
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Coherent
import Mathlib.CategoryTheory.ObjectProperty.Extensions
import ReasLib.CategoryTheory.ObjectProperty.Representatives
public import ReasLib.CategoryTheory.ObjectProperty.WeakSerre
public import ReasLib.Algebra.DirectSum.NatToInt
public import ReasLib.Algebra.Module.Graded.Reindex
public import ReasLib.Algebra.Module.Graded.Decomposition
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.Sections
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.GlobalSections
public import ReasLib.Algebra.Module.Graded.TensorProduct.NatInt
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Stalk.Tensor
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Stalk.Sheafification
public import ReasLib.RingTheory.Localization.TensorProduct
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.BasicOpen
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.GradedSections
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.DegreeOpen
public import ReasLib.RingTheory.GradedAlgebra.GeneratedBy
public import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Mathlib.Tactic.CrossRefAttribute

/-!
# Eventual sections of associated module sheaves

This module constructs the canonical maps from the homogeneous pieces of an internally graded
module to the global sections of the corresponding tensor twists of its associated sheaf.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry DirectSum TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.Proj.AssociatedModule.ShiftedSections

variable {A M : Type u} [CommRing A] [AddCommGroup M] [Module A M]
variable (𝒜 : ℕ → Submodule ℤ A) [GradedAlgebra 𝒜]
variable (ℳ : ℤ → Submodule ℤ M) [SetLike.GradedSMul 𝒜 ℳ]

/-- The degree-`n` piece is the degree-zero piece of the grading shifted by `n`. -/
@[stacks 0B5R "degree as the zero piece of a shifted grading"]
theorem degree_eq_shift_zero (ℳ : ℤ → Submodule ℤ M) (n : ℤ) :
    ℳ n = GradedModule.shiftGrading ℳ n 0 := by
  simp [GradedModule.shiftGrading]

/-- View a homogeneous element as a degree-zero element of the translated grading, without
changing its underlying module element. -/
def toShiftZero (n : ℤ) : ℳ n →+ GradedModule.shiftGrading ℳ n 0 where
  toFun m := ⟨m, by rw [← degree_eq_shift_zero ℳ n]; exact m.property⟩
  map_zero' := rfl
  map_add' _ _ := rfl

-- Expose the existing canonical action through the presentation projection locally. No second
-- choice of homogeneous action is registered for arbitrary presentations.

/-- Inclusion of a degree-one standard open into `Proj`. -/
abbrev tensorSectionCoverι (f : 𝒜 1) :
    Proj.basicOpen 𝒜 (f : A) ⟶ (⊤ : (Proj 𝒜).Opens) := homOfLE le_top

/-- The degree-one covering assumption supplies exactly the cover used for tensor sections. -/
theorem tensorSectionCover_mem (hcover : Proj.degreeOpen 𝒜 1 = ⊤) :
    Sieve.ofArrows (fun f : 𝒜 1 ↦ Proj.basicOpen 𝒜 (f : A))
        (tensorSectionCoverι 𝒜) ∈
      Opens.grothendieckTopology (Proj 𝒜) (⊤ : (Proj 𝒜).Opens) := by
  intro x hx
  have hx' : x ∈ Proj.degreeOpen 𝒜 1 := by simpa only [hcover] using hx
  obtain ⟨f, hf⟩ := Opens.mem_iSup.mp hx'
  obtain ⟨hf, hxf⟩ := Opens.mem_iSup.mp hf
  exact ⟨Proj.basicOpen 𝒜 f, homOfLE le_top,
    Sieve.ofArrows_mk _ _ (⟨f, hf⟩ : 𝒜 1), hxf⟩

/-- The degree-one cover as a cover of the opens site. -/
def tensorSectionCover (hcover : Proj.degreeOpen 𝒜 1 = ⊤) :
    (Opens.grothendieckTopology (Proj 𝒜)).Cover (⊤ : (Proj 𝒜).Opens) :=
  ⟨_, tensorSectionCover_mem 𝒜 hcover⟩

end AlgebraicGeometry.Proj.AssociatedModule.ShiftedSections

namespace AlgebraicGeometry

variable {A M : Type u} [CommRing A] [AddCommGroup M] [Module A M]
variable (𝒜 : ℕ → Submodule ℤ A) [GradedAlgebra 𝒜]
variable (ℳ : ℤ → Submodule ℤ M) [SetLike.GradedSMul 𝒜 ℳ]

end AlgebraicGeometry
