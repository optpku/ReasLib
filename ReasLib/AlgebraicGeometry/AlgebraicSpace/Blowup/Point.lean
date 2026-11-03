/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Blowup.RelativeProj

/-!
# Blowing up a decent algebraic space at a closed point

A closed point of a decent algebraic space is represented by its residue-field
closed immersion. Blowing up at that point means blowing up along this closed
subspace.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace ClosedSubspace

end ClosedSubspace

namespace Blowup

end Blowup

end AlgebraicGeometry.AlgebraicSpace
