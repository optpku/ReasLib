/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality
public import ReasLib.RepresentationTheory.Continuous.TopRep

/-!
# Continuous cohomology as an abelian group

`ContinuousCohomology.abelian` packages the degree-`n` continuous cohomology
of a topological integral representation as an additive commutative group in
a larger universe. For a fixed topological group, a morphism of coefficient
representations induces an additive homomorphism between these groups.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace ContinuousCohomology

/-- Ulifted continuous cohomology of a topological integral representation. -/
public def abelian (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (A : TopRep ℤ G) (n : ℕ) : AddCommGrpCat.{u + 1} :=
  AddCommGrpCat.uliftFunctor.{u + 1, u}.obj (AddCommGrpCat.of (continuousCohomology n A : Type u))

/-- The map induced on ulifted continuous cohomology by a representation map. -/
public def abelianMap {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {A B : TopRep ℤ G} (f : A ⟶ B) (n : ℕ) : abelian G A n ⟶ abelian G B n :=
  AddCommGrpCat.uliftFunctor.{u + 1, u}.map
    (AddCommGrpCat.ofHom
      ((ContinuousCohomology.map (ContinuousMonoidHom.id G) f n).hom.toLinearMap.toAddMonoidHom))

end ContinuousCohomology

end
