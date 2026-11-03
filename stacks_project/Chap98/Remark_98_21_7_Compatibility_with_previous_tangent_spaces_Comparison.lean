/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.TransferInstance
public import stacks_project.Chap98.«98_8_0_1_TangentSpace»
public import stacks_project.Chap98.«98_8_0_2_InfinitesimalAut»
public import stacks_project.Chap98.Lemma_98_21_2_Functor

public import ReasLib.AlgebraicGeometry.GroupoidsOver.PredeformationComparison

/-!
# Comparison of predeformation and geometric tangent spaces

The chapter import surface retains the tangent-space and infinitesimal-automorphism
foundations together with the two linear comparisons.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor
open AlgebraicGeometry.GroupoidsOver
open AlgebraicGeometry.GroupoidsOver.Predeformation

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver.Predeformation

variable {S : Scheme.{u}} [IsLocallyNoetherian S]
variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable (openImmersion : Spec (CommRingCat.of Λ) ⟶ S) [IsOpenImmersion openImmersion]
variable (kToS : Spec (CommRingCat.of k) ⟶ S) [LocallyOfFiniteType kToS]
variable (h_factor : Spec.map (CommRingCat.ofHom (algebraMap Λ k)) ≫ openImmersion = kToS)
variable (X : GroupoidsOver S) (x0 : X.p.Fiber (Over.mk kToS))

end AlgebraicGeometry.GroupoidsOver.Predeformation

