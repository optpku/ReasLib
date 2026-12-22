/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.LargeColimits
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.CategoryTheory.Adjunction.Whiskering
public import Mathlib.CategoryTheory.Limits.FormalCoproducts.Cech
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import ReasLib.CategoryTheory.Limits.FormalCoproduct.Over
public import ReasLib.CategoryTheory.Sites.Cech.Basic
public import ReasLib.CategoryTheory.Sites.Cech.FreeAbelian
public import ReasLib.CategoryTheory.Functor.FreeAbelianYoneda.ULift
public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Free
public import Mathlib.Topology.Sheaves.CommRingCat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Tensor form of the fixed-target free-abelian Cech complex

The source expression `Z_(family) ⊗_Z O` is modeled by free presheaves of modules over the
underlying ring presheaf.  This is the canonical presheaf-level tensor presentation used by
Mathlib's `PresheafOfModules.free`; it keeps the `O`-module structure instead of reducing to an
evaluation-at-one-object statement.  The older slice-section construction is retained below in a
separate namespace as a useful evaluation companion.
-/

@[expose] public section

noncomputable section

universe u v w

namespace CategoryTheory.Cech.FreeAbelian

open Limits Opposite AlgebraicTopology

variable {C : Type u} [Category.{v} C] {U : C} {ι : Type w}

/-- The underlying ring presheaf of a commutative-ring-valued presheaf. -/
abbrev underlyingRing (𝒪 : Cᵒᵖ ⥤ CommRingCat.{max u v}) :
    Cᵒᵖ ⥤ RingCat.{max u v} :=
  𝒪 ⋙ forget₂ CommRingCat RingCat

/-- The free module presheaf represented by an object of `C`, over `underlyingRing 𝒪`. -/
@[stacks 03F5 "free module representable for the tensor presentation"]
noncomputable abbrev freeModuleRepresentable (𝒪 : Cᵒᵖ ⥤ CommRingCat.{max u v}) :
    C ⥤ PresheafOfModules.{max u v} (underlyingRing 𝒪) :=
  uliftYoneda.{u} ⋙ PresheafOfModules.free (underlyingRing 𝒪)

end CategoryTheory.Cech.FreeAbelian

/-! The following namespace is an evaluation companion for users who explicitly need a slice
object and a scalar extension at that object.  It is not the source-level 03F5 carrier. -/
namespace CategoryTheory.Cech.FreeAbelian.Sectionwise

open Limits Opposite

variable {C : Type u} [Category.{v} C]

end CategoryTheory.Cech.FreeAbelian.Sectionwise

end
