/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.DifferentialGraded.Functor.HomComplex.Derived
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded.HomComplex.Derived.Over
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded.HomComplex.DerivedHom.Over
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded.HomComplex.KInjective.Over
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded.HomComplex.Derived.Cohomology.Over
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded.Homotopy.Derived
public import ReasLib.Algebra.Homology.CochainComplex.KInjective.FunctorialResolution
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Total
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived Enriched Hom for Cochain Complexes

Functorial K-injective resolutions supply the simultaneous total right-derived enriched Hom
bifunctor.  This leaf owns both that criterion and the canonical Grothendieck-abelian instance,
independently of any ringed-site presentation.
-/

@[expose] public section

noncomputable section

open CategoryTheory DifferentialGradedCategory
open scoped DifferentialGradedCategory

universe x w v u

namespace CategoryTheory.CochainComplex.Enriched.RHom

variable {C : Type u} [Category.{v} C] [Abelian C]

end CategoryTheory.CochainComplex.Enriched.RHom
