module

public import ReasLib.Analysis.Real.RatInterval
public import Mathlib.Basic.Complex.Basic

@[expose] public section

/-- A rectangle in the complex plane specified by two rational intervals. -/
abbrev RatBox := RatInterval × RatInterval

/-- Form a rectangle from its real and imaginary intervals. -/
abbrev RatBox.mk (re im : RatInterval) : RatBox := (re, im)

/-- The interval for the real coordinate. -/
abbrev RatBox.re (B : RatBox) : RatInterval := B.1

/-- The interval for the imaginary coordinate. -/
abbrev RatBox.im (B : RatBox) : RatInterval := B.2

/-- A complex number belongs to the rectangle when both coordinates lie in their intervals. -/
def RatBox.Contains (B : RatBox) (z : ℂ) : Prop :=
  B.re.Contains z.re ∧ B.im.Contains z.im

/-- The singleton rectangle with rational real and imaginary coordinates. -/
def RatBox.point (a b : ℚ) : RatBox := ⟨RatInterval.point a, RatInterval.point b⟩

/-- Compute rational endpoints enclosing every product of points in the two rectangles. -/
def RatBox.mul (A B : RatBox) : RatBox :=
  ⟨(A.re.mul B.re).sub (A.im.mul B.im),
    (A.re.mul B.im).add (A.im.mul B.re)⟩

/-- Each interval of the outer rectangle extends to both endpoints of the corresponding inner interval. -/
def RatBox.Encloses (A B : RatBox) : Prop :=
  A.re.lower ≤ B.re.lower ∧ B.re.upper ≤ A.re.upper ∧
  A.im.lower ≤ B.im.lower ∧ B.im.upper ≤ A.im.upper

/-- Decide rectangle enclosure by comparing rational endpoints. -/
instance RatBox.instDecidableEncloses (A B : RatBox) : Decidable (A.Encloses B) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Enlarging a rectangle preserves containment. -/
theorem RatBox.Contains.weaken {A B : RatBox} {z : ℂ}
    (hz : B.Contains z) (h : A.Encloses B) : A.Contains z :=
  ⟨hz.1.weaken h.1 h.2.1, hz.2.weaken h.2.2.1 h.2.2.2⟩

/-- The product rectangle contains the product of any two enclosed complex numbers. -/
theorem RatBox.Contains.mul {A B : RatBox} {z w : ℂ}
    (hz : A.Contains z) (hw : B.Contains w) : (A.mul B).Contains (z * w) := by
  constructor
  · simpa only [RatBox.mul, Complex.mul_re] using
      (hz.1.mul hw.1).sub (hz.2.mul hw.2)
  · simpa only [RatBox.mul, Complex.mul_im] using
      (hz.1.mul hw.2).add (hz.2.mul hw.1)
