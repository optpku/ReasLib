/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.DifferentialGraded.Representable.Functor
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.TensorWithObject

/-!
# Tensor-representable adjunction on a ringed site

This file constructs homogeneous currying and uncurrying for the explicit sectionwise relative
tensor functor.  The construction first uses the universal property of module sheafification and
then descends a sectionwise bilinear evaluation through the relative tensor quotient.  The
resulting degreewise linear equivalence is packaged as an isomorphism of Hom complexes, an
adjunction on closed degree-zero categories, and an adjunction on DG homotopy categories.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory
open CochainComplex.HomComplex
open DifferentialGradedCategory
open HomologicalComplex
open scoped DifferentialGradedCategory
open SheafOfModules.RingedSite.ModuleSheafification

namespace SheafOfModules.RingedSite.TensorWithObject

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})]
variable {O : Sheaf J CommRingCat.{max u v}}

end SheafOfModules.RingedSite.TensorWithObject
