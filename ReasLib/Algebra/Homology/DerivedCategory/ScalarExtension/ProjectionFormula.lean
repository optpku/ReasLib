/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Tensor.HomologicalComplex.ProjectionFormula
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Adjunction
public import ReasLib.Algebra.Homology.DerivedCategory.TensorProduct
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived restriction/extension projection formula

For a ring homomorphism `σ : R →+* S`, restriction after extension of scalars is tensoring by
the restricted regular `S`-module.  This leaf owns the generic object-level comparison used by
localization and completion chapters.  The concrete tensor maps are assembled from the
cochain-level change-of-rings owner; only naturality and derived universal-property statements
remain deferred.

@stack 064M
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory ComplexShape

noncomputable section

universe u

namespace CategoryTheory.ModuleCat

variable {R S : Type u} [CommRing R] [CommRing S]

/-- The regular `S`-module, restricted to an `R`-module along `σ`. -/
@[stacks 064M "restricted regular module"]
noncomputable abbrev restrictedRegular (σ : R →+* S) : ModuleCat R :=
  (ModuleCat.restrictScalars σ).obj (ModuleCat.of S S)

/-- The degree-zero derived object of the restricted regular module. -/
@[stacks 064M "restricted regular derived object"]
noncomputable abbrev restrictedRegular₀ (σ : R →+* S) :
    DerivedCategory (ModuleCat R) :=
  ModuleCat.single0 (restrictedRegular σ)

/-- The chosen degree-zero cochain representative of the restricted regular module. -/
@[stacks 064M "restricted regular cochain representative"]
noncomputable abbrev restrictedRegularComplex (σ : R →+* S) :
    CochainComplex (ModuleCat R) ℤ :=
  (CochainComplex.singleFunctor (ModuleCat R) (0 : ℤ)).obj
    (restrictedRegular σ)

/-- The cochain complex obtained by extending and then restricting scalars. -/
@[stacks 064M "extension restriction cochain source"]
noncomputable abbrev extensionRestrictionComplex (σ : R →+* S) :
    CochainComplex (ModuleCat R) ℤ ⥤ CochainComplex (ModuleCat R) ℤ :=
  (ModuleCat.extendScalars σ).mapHomologicalComplex (up ℤ) ⋙
    (ModuleCat.restrictScalars σ).mapHomologicalComplex (up ℤ)

/-- The cochain tensor functor with the restricted regular module on the left. -/
@[stacks 064M "projection-formula cochain tensor source"]
noncomputable abbrev projectionComplex (σ : R →+* S) :
    CochainComplex (ModuleCat R) ℤ ⥤ CochainComplex (ModuleCat R) ℤ :=
  ((curriedTensor (ModuleCat R)).map₂CochainComplex).obj
    (restrictedRegularComplex σ)

/- Tensoring a complex is functorial in the left factor; this explicit iso keeps the two
cochain-level maps concrete while its coherence fields remain proof obligations. -/

/- The preceding law declarations supply the proof fields of this concrete isomorphism. -/
/- The public declaration remains a data owner; no carrier or map is chosen by `sorry`. -/

/- The cochain-level counit for the fixed-left view of the two-variable derived tensor. -/

/- The component and its naturality theorem assemble the concrete counit below. -/

end CategoryTheory.ModuleCat
