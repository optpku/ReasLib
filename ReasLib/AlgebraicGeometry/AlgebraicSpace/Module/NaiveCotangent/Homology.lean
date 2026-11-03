/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.Single
public import Mathlib.Algebra.Homology.SingleHomology
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.NaiveCotangent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Differentials.Quasicoherent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Abelian

/-!
# Homology of naive cotangent complexes of morphisms of algebraic spaces

The cohomology sheaves of `NL[f]` are the objects `(NL[f]).homology i`. They are
quasi-coherent, vanish outside degrees `-1` and `0`, and the degree-zero homology is
canonically `Ω[f]` via the sheafified `Extension.toKaehler` augmentation.
-/

@[expose] public section

open Algebra Algebra.Extension Algebra.Generators
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Hom
open CategoryTheory CategoryTheory.Limits
open ComplexShape HomologicalComplex Opposite
open PresheafOfModules.DifferentialsConstruction
open scoped AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom.NaiveCotangent

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.Hom.NaiveCotangent
