import Stability.Quartic

/-! Integer jets. A jet consists of a quartic, one uniform error
and a validity flag, all at the same scale. Division or extraction
of a root records the required positivity tests in the result. -/
namespace Stability

structure Jet where
  p : Quartic
  err : ℤ
  ok : Bool

def jetExact (p : Quartic) : Jet := ⟨p,0,true⟩
def jetNum (a b : ℤ) : Jet :=
  ⟨quarticAffine (a*jetScale/b) 0 0,1,decide (0 < b)⟩
def jetInterval (l h b : ℤ) : Jet :=
  ⟨quarticAffine (l*jetScale/b) 0 0,(h-l)*jetScale/b+2,decide (0 < b)⟩

def jetSize (x : Jet) := quarticSize x.p + x.err
def jetLower (x : Jet) := x.p.a00 - quarticRest x.p - x.err

def jetAdd (x y : Jet) : Jet :=
  ⟨quarticAdd x.p y.p, x.err+y.err, x.ok && y.ok⟩
def jetSub (x y : Jet) : Jet :=
  ⟨quarticSub x.p y.p, x.err+y.err, x.ok && y.ok⟩

def jetTail (x y : Jet) :=
  quarticTail x.p y.p + jetSize x * y.err + x.err * quarticSize y.p

def jetMul (x y : Jet) : Jet :=
  ⟨quarticShrink (quarticMul x.p y.p),16+jetTail x y/jetScale,x.ok && y.ok⟩

def jetInverseWith (x : Jet) (p : Quartic) : Jet :=
  let r := jetSub (jetExact (quarticAffine jetScale 0 0)) (jetMul x (jetExact p))
  ⟨p,jetSize r*jetScale/jetLower x+1,x.ok && decide (0 < jetLower x)⟩

def jetRootWith (x : Jet) (p : Quartic) : Jet :=
  let z := jetExact p
  let r := jetSub x (jetMul z z)
  ⟨p,jetSize r*jetScale/jetLower z+1,
    x.ok && decide (0 < jetLower x) && decide (0 < jetLower z)⟩

def jetInverse (x : Jet) := jetInverseWith x (quarticInverse x.p)
def jetRoot (x : Jet) := jetRootWith x (quarticRoot x.p)

def jetArcList : List Jet :=
  [jetNum 701031028462 579747993825, jetNum 916929918376 1739243981475,
   jetNum 485132086496 1739243981475, jetNum 4381161344 27607047325,
   jetNum 18124404736 193249331275, jetNum 32890157056 579747993825,
   jetNum 6731624448 193249331275, jetNum 71917568 3312845679,
   jetNum 229769216 16564228395, jetNum 45613056 5521409465,
   jetNum 41943040 9938537037, jetNum 4194304 903503367,
   jetNum 33554432 7529194725]

def jetHorner : List Jet → Jet → Jet
  | [], _ => jetExact (quarticAffine 0 0 0)
  | a::l, y => jetAdd a (jetMul y (jetHorner l y))

def jetArc (u : Jet) : Jet :=
  let v := jetHorner jetArcList (jetSub (jetNum 1 2) u)
  { v with err := v.err+(2*jetScale/579168825+1) }

def jetBuffer (v : Jet) := max v.err (quarticRest v.p - v.p.a00)
def jetMean45 (v : Jet) :=
  45*(v.p.a00+jetBuffer v) + 15*(v.p.a20+v.p.a02) + 9*(v.p.a40+v.p.a04) + 5*v.p.a22

end Stability
