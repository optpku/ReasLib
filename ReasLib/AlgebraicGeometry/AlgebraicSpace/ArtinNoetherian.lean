/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Sheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Noetherian.ArtinAxioms
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Noetherian.OpennessOfVersality
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Noetherian.Representability
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType.Point
public import ReasLib.RingTheory.Regular.GRing

/-!
# Algebraic spaces from Artin axioms on locally Noetherian schemes

Recognition of presheaves on locally Noetherian schemes as restrictions of
algebraic spaces, with uniqueness up to natural isomorphism.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open AlgebraicGeometry.Scheme.Over
open AlgebraicGeometry.StandardTopology

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

end AlgebraicGeometry.AlgebraicSpace
