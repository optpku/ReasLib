/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.FieldTheory.Galois.IntegralClosure.InertiaDiagram
public import ReasLib.AlgebraicGeometry.Scheme.FundamentalGroup.FunctionField
public import ReasLib.AlgebraicGeometry.Scheme.FundamentalGroup.UnramifiedExtension
public import ReasLib.RingTheory.Henselian.FaithfullyFlat
public import ReasLib.RingTheory.Henselian.Henselization
public import ReasLib.RingTheory.Henselian.StrictHenselization
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# Inertia diagrams and the étale fundamental group

This module re-exports the inertia diagram for integral closures, the
fundamental-group map from the function field, and the construction of the
maximal unramified extension. It also provides access to henselization,
strict henselization, and the faithful flatness API for their structure maps.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.FunctionFieldExtension
open EtaleFundamentalGroup InfiniteGalois
open IsLocalRing

universe u

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
