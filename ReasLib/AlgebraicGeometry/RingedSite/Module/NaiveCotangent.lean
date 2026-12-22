/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Differentials.Conormal
public import ReasLib.CategoryTheory.Sites.AlgebraicSheaf.FreeAlgebra
public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Algebra.Category.Ring.Adjunctions
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.CategoryTheory.Sites.Adjunction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Naive cotangent complexes on a ringed site

This module uses the canonical polynomial presentations owned by `CategoryTheory.Sheaf.FreeAlgebra`
and owns the resulting two-term naive cotangent complexes.  It builds on the independent
conormal-sequence API; all constructions are generic in the site.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Sheaf
open ComplexShape
open SheafOfModules.RingedSite
open scoped ZeroObject TensorProduct

noncomputable section

universe c v w

namespace SheafOfModules.RingedSite.NaiveCotangent

variable {C : Type c} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
variable [HasWeakSheafify J CommRingCat.{w}]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [HasSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {O₁ O₂ O₃ : Sheaf J CommRingCat.{w}}

namespace Presentation

/-- The relative-differentials target of a presentationwise naive cotangent complex,
concentrated in degree zero. -/
@[stacks 08TF "conormal augmentation target", stacks 08TS "augmentation target"]
noncomputable abbrev differentialsComplex
    (phi : O₁ ⟶ O₂) (alpha : O₂ ⟶ O₃) :
    CochainComplex (SheafOfModules (Sheaf.ringSheafOfComm O₃)) ℤ :=
  (HomologicalComplex.single _ (up ℤ) 0).obj
    (relativeDifferentials (phi ≫ alpha))

namespace Augmentation

end Augmentation

end Presentation

/-- The relative-differentials target of the canonical naive cotangent complex, concentrated in
degree zero. -/
@[stacks 08TJ "degree-zero target", stacks 08TW "degree-zero target"]
noncomputable abbrev differentialsComplex
    (A : Sheaf J CommRingCat.{w}) (B : Under A) :
    CochainComplex (SheafOfModules (Sheaf.ringSheafOfComm B.right)) ℤ :=
  (HomologicalComplex.single _ (up ℤ) 0).obj
    (relativeDifferentials B.hom)

namespace Augmentation

end Augmentation

end SheafOfModules.RingedSite.NaiveCotangent

-- The degree-zero inverse data is obtained from the conormal cokernel universal property and then
-- transported through the concentrated-degree-zero comparison.  The `IsIso` declarations remain
-- Prop-level interfaces; they do not own or select the inverse morphisms.  Any `sorryAx` in the
-- data owners is inherited through square-zero, exactness, epi, and universal-property laws.
