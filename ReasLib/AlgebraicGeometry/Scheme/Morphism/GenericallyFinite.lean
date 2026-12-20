/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.GenericPoints.FiniteComponents
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite

/-!
# Generically finite morphisms

This file records two useful generically finite conditions for morphisms of schemes: finiteness of
the fibers over generic points of the target and local quasi-finiteness over a dense open of the
source. Under standard finiteness hypotheses, the source condition implies the target condition.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- A morphism is generically finite on the target when every fiber over a generic point of the
target is finite. -/
class GenericallyFiniteOnTarget {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop where
  /-- Every generic point of the target has finite inverse image. -/
  finiteGenericFiber :
    ∀ η : Y, η ∈ genericPoints Y →
      ({x : X | f.base x = η} : Set X).Finite

/-- A morphism is generically finite on the source when it is locally quasi-finite on some dense
open subscheme of its source. -/
class GenericallyFiniteOnSource {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop where
  /-- There is a dense open subscheme of the source whose induced map to the target is locally
  quasi-finite. -/
  existsDenseOpenLocallyQuasiFinite :
    ∃ U : X.Opens, Dense (U : Set X) ∧ LocallyQuasiFinite (U.ι ≫ f)

end AlgebraicGeometry.Scheme.Hom
