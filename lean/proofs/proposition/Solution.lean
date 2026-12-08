-- trureturing-ref: 319003fd4fb142c40fd66dcc33ac1295944461b1
import Target
import D5.S1.Recurrence.Residue.HannaA232694Congruences
import D5.S1.Recurrence.Invariants.PowerSeriesNormalizedContraction

open PowerSeries
open D5.S1.Recurrence.Invariants.UnitReversionSquareParity

private noncomputable def hannaInner (A : PowerSeries ℚ) : PowerSeries ℚ :=
  X * (PowerSeries.derivative (R := ℚ) A) ^ 4

private noncomputable def hannaStep (A : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun
    | 0 => 1
    | n + 1 => coeff n (A.subst (hannaInner A)) / (n + 1 : ℚ)

private theorem hannaStep_zero (A : PowerSeries ℚ) :
    constantCoeff (hannaStep A) = 1 := by
  simp [hannaStep]

private theorem hannaStep_derivative (A : PowerSeries ℚ) :
    PowerSeries.derivative (R := ℚ) (hannaStep A) = A.subst (hannaInner A) := by
  ext n
  rw [coeff_derivative]
  simp only [hannaStep, coeff_mk]
  have h : (n : ℚ) + 1 ≠ 0 := by positivity
  field_simp

private theorem hannaStep_contract {d : ℕ} {A B : PowerSeries ℚ}
    (hAB : Agree d A B) : Agree (d + 1) (hannaStep A) (hannaStep B) := by
  have hderiv : Agree (d - 1) (PowerSeries.derivative (R := ℚ) A)
      (PowerSeries.derivative (R := ℚ) B) := by
    intro n hn
    rw [coeff_derivative, coeff_derivative, hAB (n + 1) (by omega)]
  have hinner : Agree d (hannaInner A) (hannaInner B) :=
    agree_mono (agree_X (agree_pow hderiv 4)) (by omega)
  have hsubst : Agree d (A.subst (hannaInner A)) (B.subst (hannaInner B)) :=
    D5.S1.Recurrence.Invariants.CompositionalIterateCongruence.agree_subst
      (by simp [hannaInner]) (by simp [hannaInner]) hAB hinner
  intro n hn
  cases n with
  | zero => simp [hannaStep]
  | succ n =>
    simp only [hannaStep, coeff_mk]
    rw [hsubst n (by omega)]

private theorem hannaFixed_of_normalized (A : PowerSeries ℚ)
    (hA : HannaA232694Normalized A) : A = hannaStep A := by
  ext n
  cases n with
  | zero => simpa only [coeff_zero_eq_constantCoeff, hannaStep_zero] using hA.1
  | succ n =>
    have h := congrArg (coeff n) hA.2
    rw [coeff_derivative] at h
    simp only [hannaStep, coeff_mk]
    apply (eq_div_iff (by positivity : (n : ℚ) + 1 ≠ 0)).2
    simpa [hannaInner, mul_comm] using h

private theorem hannaNormalized_existsUnique : ∃! A, HannaA232694Normalized A := by
  obtain ⟨A, h0, hfixed, hunique⟩ :=
    D5.S1.Recurrence.Invariants.PowerSeriesNormalizedContraction.exists_unique_fixed
      hannaStep (fun A _ => hannaStep_zero A) (fun _ _ _ h => hannaStep_contract h)
  have heq := hannaStep_derivative A
  rw [← hfixed] at heq
  exact ⟨A, ⟨h0, heq⟩, fun B hB => hunique B hB.1 (hannaFixed_of_normalized B hB)⟩

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨hannaNormalized_existsUnique, ?_⟩
  intro A hA
  obtain ⟨a, hcoeff, _, hmodEight⟩ :=
    D5.S1.Recurrence.Residue.HannaA232694Congruences.result A hA
  exact ⟨a, hcoeff, hmodEight⟩
