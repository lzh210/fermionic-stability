import Stability.TensorPair

/-! Compatibility of the two-particle Fourier transform with simple tensors, including inputs with no L¹ bound. -/
open MeasureTheory Filter Real Set Contact
open scoped Topology ComplexInnerProductSpace ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 750000

variable {D : Type} [MeasureSpace D] [SigmaFinite (volume : Measure D)]


def doubleDot (d : D → D → ℝ) (x p : D × D) := d x.1 p.1 + d x.2 p.2

def planeWave (t : ℝ) := Complex.exp (↑(-t) * Complex.I)

lemma plane_wave_add (x y : ℝ) : planeWave (x+y) = planeWave x * planeWave y := by
  simp only [planeWave,neg_add,Complex.ofReal_add,add_mul,Complex.exp_add]

lemma tensor_integral (d : D → D → ℝ) (f g : L D) (p : D × D) :
    (∫ z, planeWave (doubleDot d z p) * tensorPair f g z) =
    (∫ x, planeWave (d x p.1) * f x) * ∫ y, planeWave (d y p.2) * g y := by
  rw [← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards [tensor_pair_ae f g] with z hz
  rw [hz,doubleDot,plane_wave_add]
  ring

variable {n : ℕ} {d : D → D → ℝ}
    {U : L D ≃ₗᵢ[ℂ] L D} {T : L (D × D) ≃ₗᵢ[ℂ] L (D × D)}

lemma tensor_fourier_l1 (hu : unitaryFourier n d U)
    (ht : unitaryFourier (n+n) (doubleDot d) T)
    {f g : L D} (hf : Integrable f) (hg : Integrable g) :
    T (tensorPair f g) = tensorPair (U f) (U g) := by
  have hi := (hf.mul_prod hg).congr (tensor_pair_ae f g).symm
  apply Lp.ext
  filter_upwards [ht _ hi,tensor_pair_ae (U f) (U g),
    Measure.quasiMeasurePreserving_fst.ae (hu f hf),
    Measure.quasiMeasurePreserving_snd.ae (hu g hg)] with p h hl hx hy
  rw [h,hl,hx,hy,pow_add,Real.sqrt_mul (by positivity),Complex.ofReal_mul]
  rw [show (∫ z, Complex.exp (↑(-doubleDot d z p)*Complex.I) * tensorPair f g z) =
    (∫ x, Complex.exp (↑(-d x p.1)*Complex.I) * f x) *
      ∫ y, Complex.exp (↑(-d y p.2)*Complex.I) * g y from tensor_integral d f g p]
  ring

lemma tensor_fourier {ι : Type} [Fintype ι] (A : PhysicalChart D ι d)
    (hu : unitaryFourier n d U) (ht : unitaryFourier (n+n) (doubleDot d) T)
    (f g : L D) : T (tensorPair f g) = tensorPair (U f) (U g) := by
  have hf : IsClosed {x | T (tensorPair x g) = tensorPair (U x) (U g)} :=
    isClosed_eq (T.continuous.comp (tensor_cont_left g))
      ((tensor_cont_left (U g)).comp U.continuous)
  refine closure_minimal (s:={x : L D | Integrable x (volume : Measure D)}) ?_ hf
    (chart_integrable_dense A f)
  intro x hx
  have hg : IsClosed {y | T (tensorPair x y) = tensorPair (U x) (U y)} :=
    isClosed_eq (T.continuous.comp (tensor_cont_right x))
      ((tensor_cont_right (U x)).comp U.continuous)
  exact closure_minimal (s:={y : L D | Integrable y (volume : Measure D)})
    (fun y hy => tensor_fourier_l1 hu ht hx hy) hg (chart_integrable_dense A g)

end
end Stability

