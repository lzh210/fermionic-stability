import Stability.Recipe

/-! Dyadic grid and integer arithmetic for the two physical parameters.
Grid endpoints have denominator 2^64. Coefficient units are 2^-100. -/
namespace Stability

def gridScale : ℤ := 18446744073709551616
def gridFactor : ℤ := 34359738368
def gridEnd : ℤ := 18446744073692774400

structure RectBox where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def boxS (q : RectBox) :=
  jetExact (quarticAffine ((q.a+q.b)*gridFactor) ((q.b-q.a)*gridFactor) 0)
def boxU (q : RectBox) :=
  jetExact (quarticAffine ((q.c+q.d)*gridFactor) 0 ((q.d-q.c)*gridFactor))
def boxPi := jetInterval 3141592653589793238 3141592653589793239 1000000000000000000
def boxMass (heavy : Bool) :=
  if heavy then jetInterval 931539511991609 931539511991612 1000000000000000
  else jetInterval 68460488008388 68460488008391 1000000000000000

def boxResult (heavy : Bool) (q : RectBox) :=
  recipeFull jetRecipe heavy boxPi (boxMass heavy) (boxS q) (boxU q)

def boxCheck (heavy : Bool) (q : RectBox) (bound : ℤ) :=
  let r := boxResult heavy q
  r.ok && decide (jetMean45 r ≤ bound)

end Stability
