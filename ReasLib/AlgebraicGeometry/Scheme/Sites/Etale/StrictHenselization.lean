/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf
public import ReasLib.RingTheory.Henselian.StrictHenselization
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.FieldTheory.IsSepClosed

/-!
# Strict henselization and the étale site

This module re-exports geometric points of schemes, structure sheaves on the standard
scheme sites, and the local algebra of strict henselization. The imports also provide
points of the étale site and the theory of separably closed fields.
-/

open CategoryTheory Opposite
open AlgebraicGeometry
open AlgebraicGeometry.Scheme.Etale.Small

universe u v

@[expose] public section

noncomputable section

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
