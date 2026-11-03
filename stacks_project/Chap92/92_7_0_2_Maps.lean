/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.DifferentialGraded.Restriction
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.HomOfCocontinuous
public import stacks_project.Chap92.«92_4_0_1_Morphism»
public import stacks_project.Chap92.Lemma_92_4_1_PolynomialOver
public import stacks_project.Chap92.«92_7_0_2_Triple»

/-!
# Ringed topos maps from the triple polynomial site

The functors `u1`, `u2`, `u3` of opposite polynomial sites induce morphisms of ringed
topoi `g1`, `g2`, `g3` with structure sheaves `O_i = g_i⁻¹ O` obtained by precomposition.
-/

@[expose] public section

open CategoryTheory Opposite
open Algebra
open CommAlgCat.Over.Polynomial
open RingedSite
open RingedSite.Chaotic
open scoped TensorProduct

noncomputable section

universe u

namespace RingedSite.Cotangent.PolynomialTriple

variable (A B C : Type u) [CommRing A] [CommRing B] [CommRing C]
variable [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]

end RingedSite.Cotangent.PolynomialTriple
