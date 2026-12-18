by
  let Q : Stability.MSPoint := ⟨m, μ, hm.1, hμ⟩
  obtain ⟨α,hα,_⟩ := Stability.critical_ratio_unique
  have inside := (PC1130Proof.window_iff hm.1 hα).mp hm
  obtain ⟨u,hu,he⟩ := (PC1130Proof.domain_iff ξ).mp hξ
  have nn := (Stability.sharp_charge_iff hα (Stability.msLab Q)).mpr
    ((Stability.ms_ratio_iff Q hα.1).mpr inside) u hu
  change 0 ≤ chargeForm Q.m Q.μ ξ
  rw [PC1130Proof.form_eq, Stability.lab_T_congr_ae _ he]
  have hb := Stability.ms_B_pos Q
  exact mul_nonneg (by positivity) nn
