/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap42.«42_50_2_1_BivariantPushforward»
public import stacks_project.Chap42.Lemma_42_36_3
public import stacks_project.Chap42.Lemma_42_44_2_VectorBundleMap
public import stacks_project.Chap42.Lemma_42_48_1_GysinAtInfinity
public import stacks_project.Chap42.Lemma_42_48_2_BaseChange
public import stacks_project.Chap42.Lemma_42_54_1_Pullback
public import stacks_project.Chap42.Remark_42_54_11_Variant_for_immersions_Bivariant
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.NormalCone.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.VectorBundle.FiniteLocallyFree

public import ReasLib.AlgebraicGeometry.BivariantClass.VirtualNormalBundle.ClosedImmersion

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Hom.VirtualNormalBundle

namespace ClosedSpecialization

/-- The one-element family of top opens covers its scheme. -/
theorem unitTop_iSup (X : Scheme.{u}) : iSup (fun _ : Unit ↦ (⊤ : X.Opens)) = ⊤ := by simp

/-- The one-element family of top opens is pairwise disjoint. -/
theorem unitTop_pairwiseDisjoint (X : Scheme.{u}) :
    Pairwise (fun _ _ : Unit ↦ Disjoint ((⊤ : X.Opens) : Set X) ((⊤ : X.Opens) : Set X)) := by
  intro a b h
  exact (h (Subsingleton.elim a b)).elim

/-- The top open of a scheme is clopen. -/
theorem unitTop_isClopen (X : Scheme.{u}) (_ : Unit) : IsClopen ((⊤ : X.Opens) : Set X) := isClopen_univ

end ClosedSpecialization

end AlgebraicGeometry.Scheme.Hom.VirtualNormalBundle

open AlgebraicGeometry AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.Scheme.Hom.VirtualNormalBundle
open scoped DirectSum

