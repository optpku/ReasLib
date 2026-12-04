/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Invertible.Torsor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.HenselianLocalRing.Functoriality
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.ResidueFieldTrdeg
public import ReasLib.FieldTheory.Transcendence.PurelyTranscendental
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.Topology.Sober

/-!
# Invertible module torsors and henselian local rings

This module collects imports on multiplicative torsors of invertible modules and
the functoriality of henselian local rings of algebraic spaces via pointed étale
neighbourhoods. It also brings in residue-field transcendence degree and
purely transcendental extensions, which are isomorphic to rational function fields.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules
open IsLocalRing TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

namespace Modules

end Modules

end AlgebraicGeometry.AlgebraicSpace
