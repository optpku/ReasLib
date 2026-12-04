/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.RelativeDualizing.Different
public import ReasLib.AlgebraicGeometry.Scheme.Module.RelativeDualizing.TraceSection
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Unramified.Local

/-!
# Imports for the support of the different

This module collects the scheme-theoretic support and annihilator constructions for the
different, together with trace constructions for relative dualizing modules. It also
exports étale morphisms and the pointwise unramified conditions defined using compatible
affine neighborhoods in the source and target.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory SheafOfModules
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom.RelativeDualizingSheaf

end AlgebraicGeometry.Scheme.Hom.RelativeDualizingSheaf
