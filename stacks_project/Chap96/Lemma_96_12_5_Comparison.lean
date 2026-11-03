/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.Colimits
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.InternalHom
public import stacks_project.Chap96.Lemma_96_12_5_AssociatedModules

/-!
# Topology comparison of quasi-coherent modules

Compatibility checks for the canonical topology transports, tensor comparison,
and internal-Hom comparison determined by a common evaluation.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.GroupoidsOver CategoryTheory CategoryTheory.Limits
open scoped SheafOfModules.RingedSite

universe u

