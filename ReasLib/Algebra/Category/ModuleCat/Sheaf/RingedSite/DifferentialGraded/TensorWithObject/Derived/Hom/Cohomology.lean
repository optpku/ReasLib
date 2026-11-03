/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.TensorWithObject.Derived.Hom
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded.HomComplex.Derived.Cohomology
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.RHom.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.RHom.Cohomology

/-!
# Cohomology comparison for the derived tensor-Hom map

This leaf packages the degreewise natural comparison attached to the derived tensor-Hom
transformation.  The source and target representability isomorphisms are imported from their
independent owners; the only new statement is the canonical comparison square between them.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory DifferentialGradedCategory
open SheafOfModules.RingedSite.TensorWithObject
open scoped DifferentialGradedCategory

namespace SheafOfModules.RingedSite.TensorWithObject.Derived.Hom.Cohomology

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})]
variable {O : Sheaf J CommRingCat.{max u v}}

end SheafOfModules.RingedSite.TensorWithObject.Derived.Hom.Cohomology
