import Stability.ChargeDual
import Stability.FormCore

/-! Sequential closability on charge L², with no loss at the endpoints.
Positivity alone suffices for this part. -/
open Real Set MeasureTheory Filter
open scoped Topology
namespace Stability
noncomputable section
set_option maxHeartbeats 650000

def ChargeClosable (P : LabPoint) : Prop :=
  ∀ w : ℕ → Site → ℂ, (∀ n, Initial (w n)) →
    Tendsto (fun n => massNorm (w n)) atTop (𝓝 0) →
    EnergyCauchy (labT P) w → Tendsto (fun n => labT P (w n)) atTop (𝓝 0)

theorem charge_closable_of_positive {P : LabPoint}
    (hp : ∀ u, Initial u → 0 ≤ labT P u) : ChargeClosable P := by
  intro w hw hl hc
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun n =>
    ha.trans_le (hp _ (hw n)),?_⟩
  intro ε hε
  obtain ⟨N,hN⟩ := hc (ε/8) (by positivity)
  obtain ⟨j,hj⟩ := ((charge_core_dense P (hw N)).eventually
    (gt_mem_nhds (show 0 < ε/8 by positivity))).exists
  let v := chargeCore (w N) j
  have hv : Initial v := charge_core_initial (hw N) _
  have hr : SiteBounded j v := charge_core_bound _ _
  have ht := test_charge_limit P hw hv hr hl
  filter_upwards [eventually_ge_atTop N,
    ht.eventually (gt_mem_nhds (show 0 < ε/8 by positivity))] with n hn hm
  have hx := initial_sub (hw n) (hw N)
  have hy := initial_sub (hw N) hv
  have he := lab_T_parallelogram P hx hy
  rw [sub_add_sub_cancel,test_charge_diff P (hw n) hv hr] at he
  have hj' : labT P (w N-v) < ε/8 := hj
  have hm' : testCharge P (w n) v < ε/8 := hm
  linarith only [he,hp _ hv,hp _ (initial_sub hx hy),hN n hn N le_rfl,hj',hm',hε]

theorem sharp_charge_closable {α : ℝ} (h : CriticalRatio α) {P : LabPoint}
    (hin : P.a/(1-P.a) ∈ Icc (1/α) α) : ChargeClosable P :=
  charge_closable_of_positive ((sharp_charge_iff h P).mpr hin)

end
end Stability
