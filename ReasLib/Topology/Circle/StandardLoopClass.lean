module

public import ReasLib.Topology.Circle.StandardLoop
public import ReasLib.AlgebraicTopology.FundamentalGroup
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Path
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic

public section

noncomputable section

open FundamentalGroup

/-- The homotopy class of the standard loop with winding number `n` in `π₁(S¹, 1)`. -/
abbrev standardLoopClass (n : ℤ) : FundamentalGroup Circle 1 :=
  fromPath ⟦standardLoop n⟧

/-- The Fourier character sends `0` to the circle basepoint. -/
lemma fourierChar_zero_eq_one : Real.fourierChar (0 : ℝ) = (1 : Circle) := by
  simp

/-- The Fourier character sends every integer to the circle basepoint. -/
lemma fourierChar_int_eq_one (n : ℤ) : Real.fourierChar (n : ℝ) = (1 : Circle) := by
  simpa [Real.fourierChar_apply', mul_assoc] using Circle.exp_two_pi_mul_int n

/-- The standard loop is the Fourier character of the lifted line `s ↦ ns`. -/
lemma standardLoop_eq_fourierChar_mul (n : ℤ) (s : unitInterval) :
    standardLoop n s = Real.fourierChar ((n : ℝ) * (s : ℝ)) := by
  rw [standardLoop_apply, Real.fourierChar_apply']
  congr 1
  ring

/-- The Fourier image of the straight segment from `0` to `n` is the standard loop of degree `n`. -/
lemma segment_zero_map_cast_eq_standardLoop (n : ℤ) :
    ((Path.segment (0 : ℝ) n).map Real.continuous_fourierChar).cast
      fourierChar_zero_eq_one.symm (fourierChar_int_eq_one n).symm = standardLoop n := by
  ext s
  rw [standardLoop_eq_fourierChar_mul]
  simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.segment_apply,
    SetLike.coe_eq_coe]
  rw [AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]
  congr 1
  ring

/-- Translating the lifted segment by an integer yields the standard loop of the translated degree. -/
lemma segment_translate_map_cast_eq_standardLoop (m n : ℤ) :
    ((Path.segment (n : ℝ) ((n + m : ℤ) : ℝ)).map Real.continuous_fourierChar).cast
      (fourierChar_int_eq_one n).symm
      (fourierChar_int_eq_one (n + m)).symm = standardLoop m := by
  ext s
  rw [standardLoop_eq_fourierChar_mul]
  simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.segment_apply,
    Int.cast_add, SetLike.coe_eq_coe]
  rw [AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]
  have hline : (1 - (s : ℝ)) * (n : ℝ) + (s : ℝ) * ((n : ℝ) + (m : ℝ)) =
      (n : ℝ) + (m : ℝ) * (s : ℝ) := by
    ring
  rw [hline]
  calc
    Real.fourierChar ((n : ℝ) + (m : ℝ) * (s : ℝ)) =
        Real.fourierChar (n : ℝ) * Real.fourierChar ((m : ℝ) * (s : ℝ)) := by
          exact Real.fourierChar.map_add_eq_mul' (n : ℝ) ((m : ℝ) * (s : ℝ))
    _ = Real.fourierChar ((m : ℝ) * (s : ℝ)) := by
          simp [fourierChar_int_eq_one]

/-- Concatenating standard loops of degrees `n` and `m` is homotopic to the loop of degree `m + n`. -/
lemma concat_standardLoop_homotopic_standardLoop_add (m n : ℤ) :
    ((standardLoop n).trans (standardLoop m)).Homotopic (standardLoop (m + n)) := by
  let expMap : C(ℝ, Circle) := ⟨Real.fourierChar, Real.continuous_fourierChar⟩
  let liftedConcat : Path (0 : ℝ) (((n + m : ℤ) : ℝ)) :=
    (Path.segment (0 : ℝ) n).trans (Path.segment (n : ℝ) (((n + m : ℤ) : ℝ)))
  let liftedSingle : Path (0 : ℝ) (((n + m : ℤ) : ℝ)) :=
    Path.segment (0 : ℝ) (((n + m : ℤ) : ℝ))
  have hlifted : liftedConcat.Homotopic liftedSingle :=
    SimplyConnectedSpace.paths_homotopic liftedConcat liftedSingle
  have hstart : Real.fourierChar (0 : ℝ) = (1 : Circle) := fourierChar_zero_eq_one
  have hmid : Real.fourierChar (n : ℝ) = (1 : Circle) := fourierChar_int_eq_one n
  have hend : Real.fourierChar (((n + m : ℤ) : ℝ)) = (1 : Circle) :=
    fourierChar_int_eq_one (n + m)
  have hmapped :
      ((liftedConcat.map expMap.continuous).cast hstart.symm hend.symm).Homotopic
        ((liftedSingle.map expMap.continuous).cast hstart.symm hend.symm) := by
    exact Path.Homotopic.pathCast (Path.Homotopic.map hlifted expMap) hstart.symm hend.symm
  have hconcat :
      ((liftedConcat.map expMap.continuous).cast hstart.symm hend.symm) =
        (standardLoop n).trans (standardLoop m) := by
    dsimp [liftedConcat, expMap]
    rw [Path.map_trans, Path.cast_trans _ _ hstart.symm hmid.symm hend.symm]
    rw [segment_zero_map_cast_eq_standardLoop, segment_translate_map_cast_eq_standardLoop]
  have hsingle :
      ((liftedSingle.map expMap.continuous).cast hstart.symm hend.symm) =
        standardLoop (m + n) := by
    dsimp [liftedSingle, expMap]
    simpa [add_comm] using segment_zero_map_cast_eq_standardLoop (n + m)
  exact hconcat.symm ▸ hsingle.symm ▸ hmapped

/-- The standard loop classes multiply by adding winding numbers in `π₁(S¹, 1)`. -/
theorem standardLoopClass_add (m n : ℤ) :
    standardLoopClass m * standardLoopClass n = standardLoopClass (m + n) := by
  change FundamentalGroup.fromPath ⟦(standardLoop n).trans (standardLoop m)⟧ =
      FundamentalGroup.fromPath ⟦standardLoop (m + n)⟧
  exact congrArg FundamentalGroup.fromPath
    (Quotient.sound (concat_standardLoop_homotopic_standardLoop_add m n))

/-- The degree-zero standard loop is the constant loop at `1`. -/
lemma standardLoop_zero_eq_refl : standardLoop 0 = Path.refl (1 : Circle) := by
  ext s
  simp [standardLoop_apply]

/-- The degree-zero standard loop class is the identity element. -/
lemma standardLoopClass_zero : standardLoopClass 0 = 1 := by
  change FundamentalGroup.fromPath ⟦standardLoop 0⟧ =
      FundamentalGroup.fromPath ⟦Path.refl (1 : Circle)⟧
  simp [standardLoop_zero_eq_refl]

/-- The standard loop classes define a homomorphism `Multiplicative ℤ →* π₁(S¹, 1)`. -/
def standardLoopClass_hom : Multiplicative ℤ →* FundamentalGroup Circle 1 :=
  { toFun := fun a ↦ standardLoopClass (Multiplicative.toAdd a)
    map_one' := standardLoopClass_zero
    map_mul' := fun a b ↦
      (standardLoopClass_add (Multiplicative.toAdd a) (Multiplicative.toAdd b)).symm }

/-- The class of the once-around loop generates the standard loop classes by integer powers. -/
theorem standardLoopClass_one_zpow (n : ℤ) :
    standardLoopClass 1 ^ n = standardLoopClass n := by
  have happly := MonoidHom.apply_mint (α := FundamentalGroup Circle 1)
    standardLoopClass_hom (Multiplicative.ofAdd n)
  simpa [standardLoopClass_hom] using happly.symm
