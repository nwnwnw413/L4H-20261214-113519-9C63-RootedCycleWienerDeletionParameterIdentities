import Target

theorem wishpool_solution : wishpool_target_prop := by
  intro t ht
  dsimp [cycleSize, removedDistance, branchCount, pendantCount]
  have ht0 : 0 ≤ t := by omega
  have ht1 : 0 ≤ t - 1 := by omega
  have hsq : 1 ≤ t ^ 2 := by nlinarith [sq_nonneg (t - 1)]
  have hpow : t ≤ t ^ 2 := by nlinarith [mul_nonneg ht0 ht1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · positivity
  · ring
  · ring
