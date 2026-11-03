/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CotangentComplex.Transitivity
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.EtalePullback

/-!
# Étale restriction of cotangent complexes of algebraic spaces

For a commutative square of algebraic spaces with étale vertical maps, this module
owns the identifications `g⁻¹ 𝒪_V ≅ p⁻¹(f⁻¹ 𝒪_Y)` and
`pullbackCotangent p f ≅ cotangent g` in `D(𝒪_U)`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Functor
open CategoryTheory.Sheaf.InternalCommRing
open CategoryTheory.Sheaf.InternalRing
open AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Cotangent
open AlgebraicGeometry.AlgebraicSpace.Modules
open HomologicalComplex
open ComplexShape
open Opposite
open AlgebraicTopology
open SheafOfModules.RingedSite
open scoped Simplicial

-- The public coefficient comparison uses a private inverse-image implementation.
set_option backward.privateInPublic true

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Cotangent

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace.Cotangent
