/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.Colimits
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.InternalHom
import StacksCheckRecall

/-!
# Quasi-coherent colimits, tensor products, and internal Hom

Quasi-coherent modules on a category fibred in groupoids have colimits agreeing
with the ambient Zariski, étale, fppf, and locally quasi-coherent categories.
Their tensor products agree across these topologies. Internal Hom from a finite
locally free module is represented by one quasi-coherent object and evaluation.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.GroupoidsOver CategoryTheory CategoryTheory.Limits
open scoped SheafOfModules.RingedSite

universe u

/- Lemma 96.12.5 (1). Quasi-coherent modules have colimits agreeing with the
ambient module and locally quasi-coherent categories. -/

/- Lemma 96.12.5 (2). Tensor products agree in the Zariski, étale, and fppf
module categories and have a common quasi-coherent value. -/

/- Lemma 96.12.5 (3). Quasi-coherent internal Hom from a finite locally free module
has one common object and evaluation in the Zariski, étale, and fppf topologies. -/

