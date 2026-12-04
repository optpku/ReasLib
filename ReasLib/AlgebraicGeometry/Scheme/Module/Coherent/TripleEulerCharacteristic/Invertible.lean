/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.TripleEulerCharacteristic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections.OverSpec
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Basic
public import ReasLib.RingTheory.Depth

/-!
# Euler characteristics of coherent triples and invertible modules

This module re-exports the Euler characteristic of a coherent triple, defined
using the section-length defect of a comparison on the closed fiber. It also
brings together tensor-invertible scheme modules, linear pullback on global
sections over an affine base, and module depth defined by regular sequences.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.CoherentTriple

end AlgebraicGeometry.Scheme.Modules.CoherentTriple
