import Stability.LinearPrice

/-! Contraction of all spatial moments with the two-column Gram matrix.
The price can have either sign in this identity. -/
open Real Set MeasureTheory Filter
namespace Stability
noncomputable section
set_option maxHeartbeats 700000

def priceMoment (L : LinearPrice) (h p q : Momentum) (m n : ℝ) :=
  L.flat*signed0 p q m n + L.quad*signed2 p q m n + L.pole*signedNeg h p q m n

def spatialI (L : LinearPrice) (c w : ℝ) (h u v : Momentum) :=
  priceMoment L h (spatialPole c h u) (spatialPole c h v)
    (spatialWidth c w h u) (spatialWidth c w h v)

def spatialSum (L : LinearPrice) (c w s : ℝ) (h z : Momentum) :=
  spatialGram c w s h z z * spatialI L c w h z z +
    (2*spatialGram c w s h z (-z)) * spatialI L c w h z (-z) +
    spatialGram c w s h (-z) (-z) * spatialI L c w h (-z) (-z)

variable {c w s m n : ℝ}

lemma price_moment (L : LinearPrice) (h p q : Momentum) (hm : 0 < m) (hn : 0 < n) :
    HasMoment (fun x => priceAt L h x * propDiff p m x * propDiff q n x)
      (priceMoment L h p q m n) := by
  apply moment_congr (moment_add (moment_add
    (moment_scale L.flat (prop_moment_zero p q hm hn))
    (moment_scale L.quad (prop_moment_two p q hm hn)))
    (moment_scale L.pole (prop_moment_neg h p q hm hn))) _ rfl
  intro x
  rw [priceAt]
  ring

theorem spatial_moment (L : LinearPrice) (hc : 0 < c) (hc' : c < 1)
    (hw : 0 < w) (s : ℝ) (h z : Momentum) :
    HasMoment (fun x => priceAt L h x * spatialQuad c w s h z x)
      (spatialSum L c w s h z) := by
  have hh (u v : Momentum) : HasMoment
      (fun x => priceAt L h x * spatialLink c w h u x * spatialLink c w h v x)
      (spatialI L c w h u v) :=
    price_moment L h _ _ (spatial_width_pos hc hc' hw h u) (spatial_width_pos hc hc' hw h v)
  apply moment_congr (moment_add (moment_add
    (moment_scale (spatialGram c w s h z z) (hh z z))
    (moment_scale (2*spatialGram c w s h z (-z)) (hh z (-z))))
    (moment_scale (spatialGram c w s h (-z) (-z)) (hh (-z) (-z)))) _ rfl
  intro x
  rw [spatialQuad,twoGram]
  ring

end
end Stability
