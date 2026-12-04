/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Topology.JacobsonSpace
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Generated
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Coherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology
public import ReasLib.AlgebraicGeometry.Scheme.Module.Support

/-!
# Imports for coherent modules supported at a point

This module re-exports coherence and finite global generation for sheaves of
modules, along with support and cohomology for scheme modules. Support is
defined by the nonzero stalks. The Noetherian and Jacobson-space imports
provide the geometric setting for studying support at a single closed point.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Modules.SingletonSupport

end AlgebraicGeometry.Scheme.Modules.SingletonSupport
