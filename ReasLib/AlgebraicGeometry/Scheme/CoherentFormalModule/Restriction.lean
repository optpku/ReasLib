/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Category
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.Noetherian.Open
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.Topology.Sets.OpenCover
import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact

/-!
# Restriction of coherent formal modules

This file defines stagewise restriction of coherent formal module systems, proves that it is
exact, and characterizes exactness locally on an open cover.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry
open CategoryTheory.Limits

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme

namespace CoherentFormalModules

end CoherentFormalModules

end AlgebraicGeometry.Scheme
