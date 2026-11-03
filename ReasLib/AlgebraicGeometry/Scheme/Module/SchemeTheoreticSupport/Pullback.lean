/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.SchemeTheoreticSupport
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import ReasLib.Algebra.Module.Torsion.BaseChange
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Scheme-theoretic support under pullback

This leaf records preservation of the annihilator-defined scheme-theoretic support of a
finite-type quasicoherent module under flat pullback.
-/

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry
namespace Scheme.Modules
namespace IsSchemeTheoreticSupport

end IsSchemeTheoreticSupport
end Scheme.Modules
end AlgebraicGeometry

end
