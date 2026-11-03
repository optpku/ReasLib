/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Topology.Sheaves.AddCommGrpCat
public import ReasLib.CategoryTheory.Homology.DoubleComplex.TotalComparison.QuasiIso
public import ReasLib.CategoryTheory.Preadditive.Limits
public import ReasLib.CategoryTheory.Sites.GlobalSections.Additive
public import stacks_project.Chap20.Definition_20_23_1
public import ReasLib.Topology.Opens.Instances

@[expose] public section

-- Declarations for this item will be appended below by the statement pipeline.

open CategoryTheory Opposite TopologicalSpace ComplexShape HomologicalComplex₂
open CategoryTheory.Limits
open CategoryTheory.Sheaf (Γ ΓRes ΓNatIsoLim)

noncomputable section

universe u

namespace TopCat.Sheaf

section

variable {X : TopCat.{u}} {ι : Type u}
variable [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]

abbrev underlyingPresheafFunctor (X : TopCat.{u}) :
    X.Sheaf AddCommGrpCat.{u} ⥤ X.Presheaf AddCommGrpCat.{u} :=
  sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}

/- Domain-style sampling for 20.40.0.1:
- primary domain: the global-sections-to-extended alternating Čech comparison for unbounded
  cochain complexes of abelian sheaves on a topological space;
- sampled owner declarations:
  `Sheaf.Γ`,
  `Sheaf.ΓRes`,
  `alternatingCechComplex`,
  `alternatingCechComplexFunctor`,
  `HomologicalComplex₂.totalFunctor`,
  `ComplexShape.embeddingUpNat.extendFunctor`,
  `Functor.mapHomologicalComplex`;
- best owner abstraction: the public comparison should be built from the canonical global-sections
  owner `Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat` and the canonical restriction maps
  `Sheaf.ΓRes`; the rowwise construction should pass through the source-facing alternating Čech
  owner `alternatingCechComplex 𝒰` from Definition `20.23.1`, functorially packaged by
  `alternatingCechComplexFunctor 𝒰`, and then extended along `embeddingUpNat`;
- primitive data: only the space `X`, the indexed family of opens `𝒰`, and the unbounded sheaf
  complex `ℱ`;
- derived API: the extended rowwise Čech bicomplex underlying the alternating comparison, its total
  complex, the canonical comparison morphism from the global-sections complex, and the row
  identification with the alternating owner from Definition `20.23.1`.

Source/core/bridge triage:
- `source-facing`: the source-facing existence-and-uniqueness theorem
  `existsUnique_globalSectionsToAlternatingCechTotalMap`;
- `core/canonical`: `Sheaf.Γ`, `Sheaf.ΓRes`, `alternatingCechComplexFunctor`,
  `embeddingUpNat.extendFunctor`, `Functor.mapHomologicalComplex`,
  `HomologicalComplex₂.totalFunctor`, and the total-complex injections `ιTotal`;
  `alternatingCechComplexFunctor`, together with the concrete bicomplex, the private
  row-zero comparison map, and the support data used to build the public total-complex
  comparison morphism.

This file therefore reuses the canonical global-sections owner `Sheaf.Γ` and the restriction maps
`Sheaf.ΓRes`, instead of keeping a raw evaluation-at-`⊤` presentation of global sections. It also
keeps the rowwise alternating Čech owner from Definition `20.23.1` visible through theorem-level
source-facing API, while leaving only the internal bicomplex and zero-row support data private. -/

abbrev underlyingAdditivePresheaf (X : TopCat.{u})
    (ℱ : X.Sheaf AddCommGrpCat.{u}) :
    X.Presheaf AddCommGrpCat.{u} :=
  ℱ.obj

-- Proof sketch: in degree `0` there are no repeated indices and the only permutation of `Fin 1`
-- is the identity, so the usual restriction family is automatically alternating.

-- Proof sketch: the degree-zero alternating comparison is defined componentwise by restriction
-- maps of sheaves, hence it is additive.

-- Proof sketch: the row-zero comparison is defined degreewise by restriction maps of sheaves;
-- compatibility with the horizontal differential is therefore naturality of these restriction maps.

-- Proof sketch: each degreewise map lands in Čech degree `0`, and the corresponding vertical
-- alternating Čech differential vanishes on these restriction families.

/- 20.40.0.1: there is a unique morphism from the global-sections complex of `ℱ` to the total
alternating Čech complex of the indexed family `𝒰` whose degree-`n` component sends a global
section to its degree-zero alternating restriction family in the `(n, 0)` summand. -/

end

end TopCat.Sheaf
