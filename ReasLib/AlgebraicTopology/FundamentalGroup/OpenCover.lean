/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Topology.OpenCover.FiniteIntersections
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Limits.Cones

/-!
# Fundamental groups of opens with a common basepoint

For an indexed family of opens `O` in `X` and a point `x` in every member,
`openCoverDiagram` sends each index `i` to `π₁(O i, x)` and each inclusion of
opens to the induced group homomorphism. The inclusions into `X` give
compatible homomorphisms to `π₁(X, x)`, forming `openCoverCocone`. Both
constructions apply to any such family of opens.
-/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits TopologicalSpace.Opens

variable {ι : Type v} {X : Type u} [TopologicalSpace X]

namespace FundamentalGroup

/-- The diagram of fundamental groups of an indexed family of opens containing a common
basepoint. Its morphisms are induced by inclusions between the opens. -/
noncomputable def openCoverDiagram
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (x : X) (hx : ∀ i, x ∈ O i) :
    TopologicalSpace.IsOpenCover.Index O ⥤ GrpCat where
  obj i := GrpCat.of (FundamentalGroup (O i) ⟨x, hx i⟩)
  map f := GrpCat.ofHom <| FundamentalGroup.mapOfEq
    ((inducedFunctor O ⋙ toTopCat (TopCat.of X)).map f).hom (by rfl)
  map_id i := by
    apply GrpCat.hom_ext
    change FundamentalGroup.mapOfEq
        ((inducedFunctor O ⋙ toTopCat (TopCat.of X)).map (𝟙 i)).hom (by rfl) =
      MonoidHom.id _
    apply MonoidHom.ext
    intro γ
    rcases γ with ⟨γ⟩
    change Path.Homotopic.Quotient _ _ at γ
    rcases γ with ⟨p⟩
    erw [FundamentalGroup.mapOfEq_apply] <;> rfl
  map_comp f g := by
    apply GrpCat.hom_ext
    change FundamentalGroup.mapOfEq
        ((inducedFunctor O ⋙ toTopCat (TopCat.of X)).map (f ≫ g)).hom (by rfl) =
      (FundamentalGroup.mapOfEq
        ((inducedFunctor O ⋙ toTopCat (TopCat.of X)).map g).hom (by rfl)).comp
        (FundamentalGroup.mapOfEq
          ((inducedFunctor O ⋙ toTopCat (TopCat.of X)).map f).hom (by rfl))
    apply MonoidHom.ext
    intro γ
    simp only [MonoidHom.comp_apply]
    rcases γ with ⟨γ⟩
    change Path.Homotopic.Quotient _ _ at γ
    rcases γ with ⟨p⟩
    erw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply,
      FundamentalGroup.mapOfEq_apply] <;> rfl

/-- Each map in the common-basepoint diagram is the homomorphism induced by the corresponding
inclusion of opens, with the common basepoint fixed. -/
theorem openCoverDiagram_map
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (x : X) (hx : ∀ i, x ∈ O i)
    {i j : TopologicalSpace.IsOpenCover.Index O} (f : i ⟶ j) :
    (openCoverDiagram O x hx).map f =
      GrpCat.ofHom (FundamentalGroup.mapOfEq
        ((inducedFunctor O ⋙ toTopCat (TopCat.of X)).map f).hom
        (show ((inducedFunctor O ⋙ toTopCat (TopCat.of X)).map f).hom
          ⟨x, hx i⟩ = ⟨x, hx j⟩ from rfl)) := rfl

/-- The cocone from fundamental groups of opens containing a common basepoint to the ambient
fundamental group, induced by the inclusions of those opens into the space. -/
noncomputable def openCoverCocone
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (x : X) (hx : ∀ i, x ∈ O i) : Cocone (openCoverDiagram O x hx) where
  pt := GrpCat.of (FundamentalGroup X x)
  ι :=
    { app := fun i ↦ GrpCat.ofHom <|
        FundamentalGroup.mapOfEq (inclusion' (O i)).hom
          (show (inclusion' (O i)).hom ⟨x, hx i⟩ = x from rfl)
      naturality := fun i j f ↦ by
        apply GrpCat.hom_ext
        change (FundamentalGroup.mapOfEq (inclusion' (O j)).hom (by rfl)).comp
            (FundamentalGroup.mapOfEq
              ((inducedFunctor O ⋙ toTopCat (TopCat.of X)).map f).hom (by rfl)) =
          FundamentalGroup.mapOfEq (inclusion' (O i)).hom (by rfl)
        apply MonoidHom.ext
        intro γ
        simp only [MonoidHom.comp_apply]
        rcases γ with ⟨γ⟩
        change Path.Homotopic.Quotient _ _ at γ
        rcases γ with ⟨p⟩
        erw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply,
          FundamentalGroup.mapOfEq_apply] <;> rfl }

/-- A leg of the common-basepoint cocone is the homomorphism induced by the ambient inclusion
of the corresponding open. -/
theorem openCoverCocone_app
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (x : X) (hx : ∀ i, x ∈ O i)
    (i : TopologicalSpace.IsOpenCover.Index O) :
    (openCoverCocone O x hx).ι.app i =
      GrpCat.ofHom (FundamentalGroup.mapOfEq (inclusion' (O i)).hom
        (show (inclusion' (O i)).hom ⟨x, hx i⟩ = x from rfl)) := rfl

end FundamentalGroup
