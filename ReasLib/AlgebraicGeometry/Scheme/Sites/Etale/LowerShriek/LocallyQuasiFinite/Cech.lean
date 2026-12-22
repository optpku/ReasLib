/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.Augment
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.Topology.Sets.OpenCover
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteSupport.Admissible
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.CompactSupport.OpenImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.LocallyQuasiFinite.OpenImmersion

/-!
# Čech chain complex of locally quasi-finite lower shrieks

An indexed family of Zariski opens on the source of a locally quasi-finite
morphism determines a functorial augmented chain complex of abelian étale
sheaves on the target, with coproduct terms `f_{∩σ,!}(F|_{∩σ})` and
augmentation `f_! F`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open AlgebraicGeometry AlgebraicGeometry.Scheme
open TopologicalSpace
open scoped BigOperators

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyQuasiFinite f]
variable [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasCoproducts.{u} (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})]
variable {ι : Type u} (𝒰 : ι → X.Opens)

/-- The Čech intersection of the members of an indexed open family selected by
a finite tuple. -/
abbrev lowerShriekCechIntersection {n : ℕ} (σ : Fin n → ι) : X.Opens :=
  ⨅ a, 𝒰 (σ a)

end AlgebraicGeometry.Scheme.Etale

end
