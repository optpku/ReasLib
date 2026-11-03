/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.Limits
import StacksCheckRecall

/-!
# Remark 103.10.5

On an algebraic stack, `QCoh` is abelian and its inclusion into `Mod` is right
exact but not exact. Cokernels and images of a map `φ` of quasi-coherent
modules agree in `Mod` and in `QCoh`, while the kernel computed in `Mod` lies
in `LQCoh^{fbc}` and `Q` of that kernel is the kernel in `QCoh`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.GroupoidsOver

universe u

variable {S : Scheme.{u}} {X : GroupoidsOver S} 

/- Remark 103.10.5: quasi-coherent modules on an algebraic stack form an abelian category. -/

/- The inclusion is right exact. -/

/- Exactness can fail, as witnessed by the affine scheme over the integers. -/

/- The ambient cokernel agrees with the included intrinsic cokernel and is quasi-coherent. -/

/- The canonical image comparison is invertible and respects the image inclusions. -/

/- The ambient kernel lies in locally quasi-coherent modules with flat base change. -/

/- Applying the quasi-coherent coreflector to that restricted ambient kernel
recovers the intrinsic kernel. -/

