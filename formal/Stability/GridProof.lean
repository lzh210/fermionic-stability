import Stability.RectGrid

/-! The only admissible tilings join along complete coincident edges.
The final score is the sum of the leaf bounds weighted by integer
areas, including the factor 45 for exact integration of quartics. -/
namespace Stability

def boxScore (q : RectBox) (bound : ℤ) :=
  (q.b-q.a)*(q.d-q.c)*bound

inductive GridOK (h : Bool) : RectBox → ℤ → Prop
  | leaf (q : RectBox) (k : ℤ) (ordered : q.a < q.b ∧ q.c < q.d)
      (check : boxCheck h q k = true) : GridOK h q (boxScore q k)
  | splitS {a b c d m i j : ℤ} :
      GridOK h ⟨a,m,c,d⟩ i → GridOK h ⟨m,b,c,d⟩ j → GridOK h ⟨a,b,c,d⟩ (i+j)
  | splitU {a b c d m i j : ℤ} :
      GridOK h ⟨a,b,c,m⟩ i → GridOK h ⟨a,b,m,d⟩ j → GridOK h ⟨a,b,c,d⟩ (i+j)

def firstBox : RectBox := ⟨0,gridEnd,0,gridScale⟩

end Stability
