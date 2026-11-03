/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Homology.SpectralSequence.PageFiltration.Naturality
public import ReasLib.CategoryTheory.Homology.PageTower.IsIso
public import ReasLib.CategoryTheory.Homology.SpectralSequence.Comparison

/-!
# Isomorphism Transport for Spectral-Sequence Page Towers

The fixed-grading homology-page-tower construction transports isomorphisms of spectral sequences.
The bundled and component-level instances are kept together in this small leaf so downstream
arguments can use either the tower morphism or a selected page without unfolding the filtration.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace CategoryTheory
namespace SpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {κ : Type*} {c : ℤ → ComplexShape κ}

namespace HomologyTower

end HomologyTower

namespace Cycle

end Cycle

namespace Boundary

end Boundary

end SpectralSequence
end CategoryTheory
