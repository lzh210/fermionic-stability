import Stability.RectGrid

/-! Reuse constant coefficient jets for range control and propagate
one additional bound on the difference of two evaluations. -/
namespace Stability

structure SlopeJet where
  value : Jet
  rate : ℤ

def slopeConst (v : Jet) : SlopeJet := ⟨v,0⟩
def slopeNum (a b : ℤ) := slopeConst (jetNum a b)
def slopeAdd (u v : SlopeJet) : SlopeJet := ⟨jetAdd u.value v.value,u.rate+v.rate⟩
def slopeSub (u v : SlopeJet) : SlopeJet := ⟨jetSub u.value v.value,u.rate+v.rate⟩
def slopeMul (u v : SlopeJet) : SlopeJet :=
  ⟨jetMul u.value v.value,
    (jetSize u.value*v.rate+u.rate*jetSize v.value)/jetScale+1⟩

def slopeInverse (u : SlopeJet) : SlopeJet :=
  ⟨jetInverse u.value,u.rate*jetScale*jetScale/(jetLower u.value*jetLower u.value)+1⟩

def slopeRoot (u : SlopeJet) : SlopeJet :=
  ⟨jetRoot u.value,u.rate*jetScale/min jetScale (jetLower u.value)+1⟩

def slopeArc (u : SlopeJet) : SlopeJet :=
  ⟨⟨quarticAffine jetScale 0 0, jetScale, u.value.ok && decide (0 < jetLower u.value)⟩,u.rate⟩

def slopeRecipe : Recipe SlopeJet :=
  ⟨slopeNum,slopeAdd,slopeSub,slopeMul,slopeInverse,slopeRoot,slopeArc⟩

def slopeS : SlopeJet :=
  ⟨jetInterval 1099511627775 1099511627776 1099511627776,jetScale⟩
def slopeU := slopeConst (jetInterval (-1) 1 1)

def slopeResult (h : Bool) := recipeTop slopeRecipe h
  (slopeConst boxPi) (slopeConst (boxMass h)) slopeS slopeU

end Stability
