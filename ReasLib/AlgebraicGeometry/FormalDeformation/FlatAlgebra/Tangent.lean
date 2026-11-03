/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Endomorphism
public import ReasLib.AlgebraicGeometry.FormalDeformation.FlatAlgebra.DualNumber
public import ReasLib.AlgebraicGeometry.FormalDeformation.TangentSpace
public import ReasLib.RingTheory.DualNumber.Derivation
public import ReasLib.RingTheory.RingHom.SquareZero.Split
public import ReasLib.RingTheory.RingHom.SquareZero.IsoClass

/-!
# Tangent classes and infinitesimal automorphisms of flat algebras

The dual-number fibre of the residue slice classifies first-order flat algebra
extensions. Its tangent classes are parametrized by naive cotangent Ext¹, and
the automorphisms of its trivial object are parametrized by derivations.
-/

@[expose] public section

open CategoryTheory Functor ArtinianLocalAlgCat TrivSqZeroExt
open RingHom.SquareZeroExtension

noncomputable section

universe u

namespace FlatAlgebraCat

variable (Λ k : Type u) [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

set_option backward.privateInPublic true

end FlatAlgebraCat
