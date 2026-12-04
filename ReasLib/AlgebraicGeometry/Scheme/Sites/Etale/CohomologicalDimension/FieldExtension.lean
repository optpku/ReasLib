/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.CohomologicalDimension
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.SetTheory.Cardinal.ENat

/-!
# Étale cohomological dimension and field extensions

This module re-exports the definition of étale cohomological dimension, which
can be applied to the spectra of a field and an extension field. It also exports
affine schemes and the cardinal-valued transcendence degree from the theory of
algebraic independence.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {K : Type u} [Field K]
variable [HasSheafify (Spec (CommRingCat.of K)).smallEtaleTopology AddCommGrpCat.{u}]
variable [HasExt.{u} (Sheaf (Spec (CommRingCat.of K)).smallEtaleTopology AddCommGrpCat.{u})]
variable {L : Type u} [Field L] [Algebra K L]
variable [HasSheafify (Spec (CommRingCat.of L)).smallEtaleTopology AddCommGrpCat.{u}]
variable [HasExt.{u} (Sheaf (Spec (CommRingCat.of L)).smallEtaleTopology AddCommGrpCat.{u})]

end AlgebraicGeometry.Scheme

end
