/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Hilbert.Functor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Quot.ProperSupport
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback.Sections

/-!
# Hilbert functor as Quot of the structure sheaf

A finite-presentation morphism `f : X ⟶ B` of algebraic spaces has Hilbert
functor `Hilb_{X/B}` naturally isomorphic to `Quot_{𝒪_X/X/B}`. Objectwise, a
closed subspace `Z ⊂ X_T` with `Z ⟶ T` of finite presentation, flat, and proper
is sent to the quotient `𝒪_{X_T} ⟶ ι_* 𝒪_Z` given by `Hom.idealSheafMap`,
transported along `Modules.structureModulePullbackIso` so that the source is
`fiberF f 𝒪_X`. The inverse cuts out `Z` from the kernel of the transported map
`𝒪_{X_T} ⟶ Q`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits Opposite
open AlgebraicGeometry.AlgebraicSpace.Quot (fiber )

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hilbert

variable {S : Scheme.{u}} {X B : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.Hilbert

