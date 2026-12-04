/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.VirtualNormalBundle.ClosedImmersion
public import ReasLib.AlgebraicGeometry.ChowGroup.VectorBundle.ShortExact

/-!
# Imports for virtual normal bundles and short exact sequences

This module re-exports the closed-immersion module for virtual normal
bundles and the Chow group module on classes of subbundles appearing
in short exact sequences of vector bundles.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open AlgebraicGeometry.ChowGroup.AssociatedVectorBundle.ShortExact
open scoped DirectSum

noncomputable section

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace Hom
namespace VirtualNormalBundle
namespace ShortExact

end ShortExact
end VirtualNormalBundle
end Hom
end Scheme
end AlgebraicGeometry
