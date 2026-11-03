/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Kunneth.GlobalSections.TorIndependence
public import stacks_project.Chap36.«36_3_5_1_DerivedQCoh»
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpace.Module.Derived
open RingedSpace.ModuleDerived
open RingedSite.Hom.DerivedAdjunction

universe u

/- Lemma 36.23.1 (1): for quasi-compact and quasi-separated morphisms from
Tor-independent schemes over a common base, the canonical derived Künneth morphism is an
isomorphism on objects of `D_QCoh`. -/

/- Lemma 36.23.1 (2): when the common base is affine, the canonical global Künneth
morphism for quasi-compact and quasi-separated Tor-independent schemes is an isomorphism on
objects of `D_QCoh`. -/

