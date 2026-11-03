/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RelativeCycle.Functor
public import ReasLib.AlgebraicGeometry.RelativeCycle.Reduction
public import stacks_project.Chap62.Definition_62_6_1_Specialization

/-!
# Effective-cycle transport compatibility

The mathematical constructions are provided by their shared owners. The
source-level family spellings and the two compatibility abbreviations preserve
the directed inverse-limit construction's existing interface.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.RelativeCycle

/-- Compatibility spelling for the canonical nested pullback isomorphism. -/
abbrev pullbackSndAssocIso {X S S' S'' : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S)
    (h : S'' ⟶ S') :
    pullback (pullback.snd f g) h ≅ pullback f (h ≫ g) :=
  pullbackLeftPullbackSndIso f g h

namespace InverseLimit

end InverseLimit

end AlgebraicGeometry.RelativeCycle
