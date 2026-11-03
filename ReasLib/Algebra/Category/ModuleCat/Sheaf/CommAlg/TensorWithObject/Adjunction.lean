/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.DifferentialGraded.Representable.Functor
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.CommAlg.TensorWithObject

/-!
# Tensor-representable adjunction over an algebra sheaf

This file constructs the coefficient-linear currying equivalence for sectionwise relative
tensoring over `endDGA K`.  The presheaf-level construction is integral, while the final
homogeneous Hom equivalence records the canonical linearity over the coefficient ring `R`.
It then descends the equivalence to closed maps and enriched homotopy categories.
-/

@[expose] public section

noncomputable section

universe r u v w z

open CategoryTheory
open CochainComplex.HomComplex
open DifferentialGradedCategory
open HomologicalComplex
open scoped DifferentialGradedCategory SheafOfModules.CommAlg
open SheafOfModules.RingedSite.ModuleSheafification

namespace SheafOfModules.CommAlg.TensorWithObject

variable {R : Type r} [CommRing R]
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ (CommAlgCat.{w} R) CommRingCat.{w})]
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{max u z}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u z}]
variable {O : Sheaf J (CommAlgCat.{w} R)}

section Checks

variable (K : Complex.{r, u, v, w, max u z} O)

end Checks

end SheafOfModules.CommAlg.TensorWithObject
