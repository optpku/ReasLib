/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.FormalCompletion.PseudoCoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.FormalCompletion.OpenSections

/-!
# Algebraization of complexes on formal completions

This module collects pseudo-coherence and derived sections on opens of a
formal completion. It provides the setting for asking when a compatible
system of complexes on the infinitesimal thickenings comes from a complex
on the original scheme.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open RingedSite.Hom.DerivedAdjunction

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived.FormalCompletion.System

end AlgebraicGeometry.Scheme.ModuleDerived.FormalCompletion.System
