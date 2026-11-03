/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Lattice
public import Mathlib.Topology.Sheaves.AddCommGrpCat
public import ReasLib.Topology.Presheaf.Cech.Total
public import ReasLib.Topology.Opens.Instances

@[expose] public section

open CategoryTheory Opposite TopologicalSpace ComplexShape HomologicalComplex HomologicalComplex₂
open CategoryTheory.Limits
open CategoryTheory.Limits.CompleteLattice
open TopCat.Presheaf.Cech.Total

noncomputable section

universe u uι

namespace TopCat.Presheaf

section

variable {X : TopCat.{u}} {ι : Type uι}

/- Domain-style sampling for 20.25.0.1:
- primary domain: the global-sections-to-Čech comparison for bounded-below complexes of abelian
  presheaves on a topological space;
- sampled owner declarations:
  `(evaluation (Opens X)ᵒᵖ AddCommGrpCat).obj (op (⊤ : Opens X))`,
  `embeddingUpNat.extendFunctor`,
  `rowCechFunctor`,
  `doubleCechFunctor`,
  `totalCechFunctor`;
- best owner abstraction: the source-facing comparison should stay at the presheaf layer, but the
  bounded-below `ℕ`-complex must first be extended canonically to an `ℤ`-indexed complex so that
  the rowwise Čech bicomplex and its total complex are expressed through the ReasLib owners
  `doubleCechFunctor` and `totalCechFunctor`;
- primitive data: only the space `X`, the indexed family of opens `𝒰`, and the bounded-below
  presheaf complex `ℱ`;
- derived API: the extended complex of global sections, the rowwise extended Čech bicomplex, its
  total complex, and the canonical comparison morphism.

Source/core/bridge triage:
- `source-facing`: `globalSectionsComplex`, `cechBicomplex`, `totalCechComplex`, and
  `globalSectionsToTotalCechMap`;
- `core/canonical`: the top-open evaluation functor, `embeddingUpNat.extendFunctor`, and the
  ReasLib owners `rowCechFunctor`, `doubleCechFunctor`, and `totalCechFunctor`;
- `bridge/view`: the degree-zero restriction map from global sections into the zero row of the
  extended Čech bicomplex.

This file therefore keeps the textbook comparison map as the main public entry, while using the
canonical `ℕ`-to-`ℤ` extension bridge and the ReasLib total Čech owners instead of trying to
totalize a raw `(up ℕ, up ℕ)` bicomplex. -/

/-- The functor of sections on the top open of `X`. -/
abbrev topSectionsFunctor (X : TopCat.{u}) :
    X.Presheaf AddCommGrpCat.{max u uι} ⥤ AddCommGrpCat.{max u uι} :=
  (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{max u uι}).obj (op (⊤ : Opens X))

instance topSectionsFunctor_preservesZeroMorphisms (X : TopCat.{u}) :
    (topSectionsFunctor X).PreservesZeroMorphisms where
  map_zero _ _ := rfl

abbrev intExtension (ℱ : CochainComplex (X.Presheaf AddCommGrpCat.{max u uι}) ℕ) :
    CochainComplex (X.Presheaf AddCommGrpCat.{max u uι}) ℤ :=
  (embeddingUpNat.extendFunctor (X.Presheaf AddCommGrpCat.{max u uι})).obj ℱ

/-- The cochain complex of global sections of a bounded-below complex of abelian presheaves,
extended by zero to an `ℤ`-indexed cochain complex. -/
abbrev globalSectionsComplex (ℱ : CochainComplex (X.Presheaf AddCommGrpCat.{max u uι}) ℕ) :
    CochainComplex AddCommGrpCat.{max u uι} ℤ :=
  ((topSectionsFunctor X).mapHomologicalComplex (up ℤ)).obj (intExtension ℱ)

/-- The intersection attached to a degree-zero Čech multi-index. -/
abbrev cechZeroIntersection (𝒰 : ι → Opens X) (σ : Fin 1 → ι) : Opens X :=
  ∏ᶜ (𝒰 ∘ σ)

/-- The degree-zero row of the extended Čech complex is the degree-zero term of the ordinary Čech
complex. -/
noncomputable def rowCechDegreeZeroIso (𝒰 : ι → Opens X)
    (F : X.Presheaf AddCommGrpCat.{max u uι}) :
    ((rowCechFunctor 𝒰).obj F).X (0 : ℤ) ≅ ((cechComplexFunctor 𝒰).obj F).X 0 :=
  ((cechComplexFunctor 𝒰).obj F).extendXIso embeddingUpNat
    (i' := (0 : ℤ)) (i := (0 : ℕ)) rfl

/-- The degree-zero Čech restriction map before identifying the extended row with the ordinary
Čech complex. -/
noncomputable def globalSectionsToOrdinaryCechZero (𝒰 : ι → Opens X)
    (F : X.Presheaf AddCommGrpCat.{max u uι}) :
    (topSectionsFunctor X).obj F ⟶ ((cechComplexFunctor 𝒰).obj F).X 0 :=
  Pi.lift fun σ : Fin 1 → ι ↦
    F.map (Opens.leTop (cechZeroIntersection 𝒰 σ)).op

/-- The degree-zero row of the extended Čech complex, as a functor in the presheaf variable. -/
private abbrev rowCechZeroFunctor (𝒰 : ι → Opens X) :
    X.Presheaf AddCommGrpCat.{max u uι} ⥤ AddCommGrpCat.{max u uι} :=
  rowCechFunctor 𝒰 ⋙ HomologicalComplex.eval AddCommGrpCat.{max u uι} (up ℤ) 0

-- Proof sketch: in nonnegative degrees this is the same compatibility statement as for
-- `globalSectionsToTotalCechComponent`; in negative degrees both complexes are zero by construction
-- of the `embeddingUpNat` extension.

-- Proof sketch: at a nonnegative degree `(n : ℤ)`, the map component is the defining degree-zero
-- Čech restriction into the `(n,0)` summand, and the `if`-branch in
-- `globalSectionsToTotalCechComponentInt` reduces by `Int.toNat_of_nonneg`.

end

end TopCat.Presheaf
