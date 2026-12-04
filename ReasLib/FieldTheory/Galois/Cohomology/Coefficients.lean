/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Action.ModuleCat.OpenStabilizer.Definition
public import ReasLib.RingTheory.RootsOfUnity.Action
public import Mathlib.Algebra.Group.TypeTags.Hom
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.FieldTheory.IsSepClosed

/-!
# Background for Galois cohomology coefficients

This module re-exports the category of discrete modules with continuous group
actions, the restriction of automorphisms to roots of unity, and the theory of
absolute Galois groups and separable closures. It also makes available the
`ZMod` module and additive–multiplicative type tag infrastructure used with
torsion coefficients.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Action ModuleCat

universe u

noncomputable section

namespace GaloisCohomology

variable (K Ksep : Type u) [Field K] [Field Ksep]
  [Algebra K Ksep] [IsSepClosure K Ksep]

end GaloisCohomology

end
