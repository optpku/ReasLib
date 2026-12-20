/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Limits
public import ReasLib.AlgebraicGeometry.Scheme.Cover.AffineFamily

/-!
# Operations on finite affine families

This leaf supplies reindexing, composition, singleton, finite-coproduct
singleton, and affine base-change constructors for `AffineFamilyOver`.
Topology-specific closure theorems live with the corresponding cover condition.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry

noncomputable section

namespace AffineFamilyOver

variable {T : Scheme.{u}}

/-- Reindex a finite affine family over an arbitrary finite type by `Fin`. -/
def ofFintype (I : Type v) [Fintype I] (U : I → Scheme.{u})
    (map : (i : I) → U i ⟶ T) (isAffine : ∀ i, IsAffine (U i)) :
    AffineFamilyOver T where
  n := Fintype.card I
  U := fun j ↦ U ((Fintype.equivFin I).symm j)
  map := fun j ↦ map ((Fintype.equivFin I).symm j)
  isAffine := fun j ↦ isAffine ((Fintype.equivFin I).symm j)

/-- The sigma-indexed composite of a finite affine family with finite affine
families over its charts. -/
def comp (family : AffineFamilyOver T)
    (refining : (i : Fin family.n) → AffineFamilyOver (family.U i)) :
    AffineFamilyOver T :=
  ofFintype
    (Sigma fun i : Fin family.n ↦ Fin (refining i).n)
    (fun p ↦ (refining p.1).U p.2)
    (fun p ↦ (refining p.1).map p.2 ≫ family.map p.1)
    (fun p ↦ (refining p.1).isAffine p.2)

/-- The singleton affine family associated to one map with affine source. -/
def singleton {U V : Scheme.{u}} (map : V ⟶ U) (hV : IsAffine V) :
    AffineFamilyOver U where
  n := 1
  U := fun _ ↦ V
  map := fun _ ↦ map
  isAffine := fun _ ↦ hV

variable {T' : Scheme.{u}}

end AffineFamilyOver

end

end AlgebraicGeometry
