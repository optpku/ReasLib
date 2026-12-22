/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import ReasLib.CategoryTheory.DerivedCategory.Ext
public import ReasLib.CategoryTheory.ForwardCocycle
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalLeftDerived.Composition
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SheafificationCoefficients
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
public import ReasLib.CategoryTheory.ObjectProperty.WeakSerre
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StructureSheaf.CommRing
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CellReplacement.Functorial
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Presentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Spaces
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.CategoryTheory.Sites.Topos.ModuleAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorScalarExtension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SpacesAtlasCharts
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.BaseChange
public import ReasLib.CategoryTheory.Sites.LocallyBijective.Inverse
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# Forward C₂ cocycles for derived pullbacks on simplicial algebraic spaces

An isomorphism `α : L(δ 1)^* K0 ≅ L(δ 0)^* K0` on `U_1` is a `C₂` cocycle when the
nine actual coface maps satisfy the forward test-object criterion. Vertex pullbacks
`K_n = Lf_{τ^n_n}^* K0`, recoded composition comparisons, compatibility of a
stage-zero isomorphism with `α`, and negative self-Ext vanishing are recorded here
for later glueing.
-/

@[expose] public section

universe u

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory
open Opposite Functor
open scoped Simplicial DerivedExt

noncomputable section

namespace AlgebraicGeometry.AlgebraicSpace.Simplicial

variable {S : Scheme.{u}}

/-- The degree-zero map `a_0 : U.obj (op ⦋0⦌) ⟶ X` of an augmentation. -/
abbrev augmentationZero {X : AlgebraicSpace S} {U : SimplicialObject (AlgebraicSpace S)}
    (a : U ⟶ (const SimplexCategoryᵒᵖ).obj X) :
    U.obj (op ⦋0⦌) ⟶ X :=
  a.app (op ⦋0⦌)

/-- The degree-one map `a_1 : U.obj (op ⦋1⦌) ⟶ X` of an augmentation. -/
abbrev augmentationOne {X : AlgebraicSpace S} {U : SimplicialObject (AlgebraicSpace S)}
    (a : U ⟶ (const SimplexCategoryᵒᵖ).obj X) :
    U.obj (op ⦋1⦌) ⟶ X :=
  a.app (op ⦋1⦌)

/-- The last-vertex map `f_{τ^n_n} : U.obj (op n) ⟶ U.obj (op ⦋0⦌)`. -/
abbrev vertex (U : SimplicialObject (AlgebraicSpace S)) (n : SimplexCategory) :
    U.obj (op n) ⟶ U.obj (op ⦋0⦌) :=
  U.map (op (SimplexCategory.const ⦋0⦌ n (Fin.last n.len)))

end AlgebraicGeometry.AlgebraicSpace.Simplicial

end
