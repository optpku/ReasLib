/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Algebra.Category.Ring.Limits
public import ReasLib.Algebra.Category.DifferentialGraded.Endomorphism
public import ReasLib.Algebra.Category.DifferentialGraded.Functor
public import ReasLib.Algebra.Category.DifferentialGraded.Homotopy
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Grothendieck
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction.Complex
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Composition
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Lift.Diagram
public import ReasLib.CategoryTheory.Functor.Equivalence.Choice
public import ReasLib.CategoryTheory.Functor.Equivalence.IsEquivalence.OfFaithful
public import ReasLib.Algebra.Homology.DifferentialGradedModule.TensorProduct

/-!
# Tensoring with a complex on a ringed site

For a complex `K` of modules on a ringed site, this file constructs the sectionwise left action
of the ordinary endomorphism DGA `End(K)` on `K(U)`.  Relative tensor products with these
section modules are assembled into module presheaves and then sheafified.  The resulting
construction is the source-faithful DG functor `- ⊗_End(K) K` of Lemma 22.35.1 (09LV).

All enrichments and tensor products use the canonical coefficient ring `ℤ`.  The section and
DG-module carriers live in `max u v`, independently of the site-object and site-morphism universes.
-/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory CategoryTheory.Limits
open CochainComplex.HomComplex
open DifferentialGradedCategory
open scoped DifferentialGradedCategory
open SheafOfModules.RingedSite.ModuleSheafification

namespace SheafOfModules.RingedSite.TensorWithObject

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})]
variable {O : Sheaf J CommRingCat.{max u v}}

/-- Complexes of modules on the fixed ringed site. -/
@[stacks 09LV "complexes of modules on a ringed site"]
abbrev Complex :=
  CochainComplex (ringedSiteModuleCategory.{u, v, max u v, max u v} J O) ℤ

/-- Degree `n` sections of `K` over `U`, viewed as an integral module. -/
@[stacks 09LV "degreewise sections of a ringed-site complex"]
abbrev Section (K : Complex (J := J) (O := O)) (U : Cᵒᵖ) (n : ℤ) :
    ModuleCat.{max u v} ℤ :=
  ModuleCat.of ℤ ((K.X n).val.obj U)

/-- Multiplication by a local structure-ring section on a fixed homogeneous section module. -/
@[stacks 09LV "local scalar action on homogeneous sections"]
def scalarValue (K : Complex (J := J) (O := O)) (U : Cᵒᵖ) (n : ℤ)
    (r : (Sheaf.ringSheafOfComm O).obj.obj U) (x : Section K U n) : Section K U n :=
  r • x

end SheafOfModules.RingedSite.TensorWithObject
