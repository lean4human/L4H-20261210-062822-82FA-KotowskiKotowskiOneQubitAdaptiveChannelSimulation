import Target
import Obstruction

open Matrix Polynomial Classical OneQubitObstruction OneQubitSimulation
open scoped BigOperators CStarAlgebra ComplexOrder MatrixOrder

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  obtain ⟨R,q0,hq0,h⟩ := h
  obtain ⟨s,hsbig⟩ := exists_nat_gt (4*(4:ℝ)^R/q0)
  have hsr : 0 < (s:ℝ) := lt_trans (by positivity) hsbig
  have hs : 0 < s := by exact_mod_cast hsr
  let m := 2*s-1
  have hd : m+1 = 2*s := by dsimp [m]; omega
  have hsd : s ≤ m+1 := by omega
  let K := baseKraus m s
  let phi : Channel (m+1) := channelOfKraus K (baseKraus_normalized m s hs)
  obtain ⟨p,q,hq,hmap⟩ := h (m+1) phi
  have hq' : 0 ≤ q := le_trans (le_of_lt hq0) hq
  have hmap' : ∀ X : SystemMatrix (m+1), p.mixtureMap X =
          (q:ℂ) • ∑ j, baseKraus m s j * X * (baseKraus m s j)ᴴ := by
    intro X
    rw [hmap X]
    change (q:ℂ) • CStarMatrix.ofMatrix.symm (krausCP K (CStarMatrix.ofMatrix X)) = _
    rw [krausCP_apply]
  have hb := impossibility_quantitative hs hsd hd p q hq' hmap'
  have hlarge : 4*(4:ℝ)^R < (s:ℝ)*q0 := (div_lt_iff₀ hq0).mp hsbig
  have hmul := mul_le_mul_of_nonneg_left hq (le_of_lt hsr)
  nlinarith
