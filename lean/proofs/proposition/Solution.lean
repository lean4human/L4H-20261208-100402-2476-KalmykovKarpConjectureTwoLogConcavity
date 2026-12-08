-- trureturing-ref: 319003fd4fb142c40fd66dcc33ac1295944461b1
import Target
import D5.S3.Analytic.HypergeometricShiftTuran.FunctionResult

/-- Concavity of the logarithm bounds the products at the two complementary shifts. -/
private theorem turanian_nonneg_of_log_concave {f : ℝ → ℝ}
    (hpos : ∀ μ : ℝ, 1 ≤ μ → 0 < f μ)
    (hconcave : ConcaveOn ℝ (Set.Ici 1) (fun μ => Real.log (f μ)))
    {μ α β : ℝ} (hμ : 1 ≤ μ) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    0 ≤ f (μ + α) * f (μ + β) - f μ * f (μ + α + β) := by
  by_cases hzero : α + β = 0
  · have ha : α = 0 := by linarith
    have hb : β = 0 := by linarith
    simp [ha, hb]
  have htotal : 0 < α + β := lt_of_le_of_ne (add_nonneg hα hβ) (Ne.symm hzero)
  have hend : μ + α + β ∈ Set.Ici (1 : ℝ) := by
    change 1 ≤ μ + α + β
    linarith
  let a : ℝ := α / (α + β)
  let b : ℝ := β / (α + β)
  have ha : 0 ≤ a := div_nonneg hα htotal.le
  have hb : 0 ≤ b := div_nonneg hβ htotal.le
  have hab : a + b = 1 := by
    dsimp [a, b]
    rw [← add_div, div_self hzero]
  have hleft : b * μ + a * (μ + α + β) = μ + α := by
    dsimp [a, b]
    field_simp [hzero]
    ring
  have hright : a * μ + b * (μ + α + β) = μ + β := by
    dsimp [a, b]
    field_simp [hzero]
    ring
  have halpha := hconcave.2 hμ hend hb ha (by rw [add_comm, hab])
  have hbeta := hconcave.2 hμ hend ha hb hab
  simp only [smul_eq_mul, hleft] at halpha
  simp only [smul_eq_mul, hright] at hbeta
  have hsum : Real.log (f μ) + Real.log (f (μ + α + β)) ≤
      Real.log (f (μ + α)) + Real.log (f (μ + β)) := by
    calc
      _ = (a + b) * Real.log (f μ) + (a + b) * Real.log (f (μ + α + β)) := by
        simp [hab]
      _ = (b * Real.log (f μ) + a * Real.log (f (μ + α + β))) +
          (a * Real.log (f μ) + b * Real.log (f (μ + α + β))) := by ring
      _ ≤ _ := add_le_add halpha hbeta
  have hp := hpos μ hμ
  have hpa := hpos (μ + α) (by linarith)
  have hpb := hpos (μ + β) (by linarith)
  have hpab := hpos (μ + α + β) hend
  rw [← Real.log_mul hp.ne' hpab.ne', ← Real.log_mul hpa.ne' hpb.ne'] at hsum
  exact sub_nonneg.mpr ((Real.log_le_log_iff (mul_pos hp hpab) (mul_pos hpa hpb)).mp hsum)

open D5.S3.Analytic.HypergeometricShiftTuran

/-- Empty unshifted blocks in equation (3) give the series of equation (10). -/
private theorem empty_unshifted_eq {p q : ℕ} (a : Fin p → ℝ) (b : Fin q → ℝ)
    (μ x : ℝ) :
    KalmykovKarpLogConcavity.fval (fun i : Fin 0 => Fin.elim0 i)
      (fun j : Fin 0 => Fin.elim0 j) a b μ x = FunctionResult.fval a b μ x := by
  unfold KalmykovKarpLogConcavity.fval FunctionResult.fval
  congr 1
  funext n
  simp [KalmykovKarpLogConcavity.pochRatio, KalmykovKarpLogConcavity.gammaRatio, Defs.coeff]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply FunctionResult.result
  intro p q a b hp hpq ha hb hcond μ α β x hμ hα hβ hx
  let empty : Fin 0 → ℝ := Fin.elim0
  have hlog := h 0 0 p q empty empty a b (le_refl 0) hp hpq
    (fun i => Fin.elim0 i) (fun j => Fin.elim0 j) ha hb
    (fun _ hj => (Nat.not_lt_zero _ hj).elim) hcond x hx
  simp only [empty, empty_unshifted_eq] at hlog
  exact turanian_nonneg_of_log_concave hlog.1 hlog.2 hμ hα hβ
