import Target
import MirrorPrefix

theorem wishpool_solution : wishpool_target_prop := by
  intro x x0 x1 h m w hw
  obtain ⟨i,hi⟩ := hw
  obtain ⟨j,_,hj⟩ := Mirror.mirrorStart h x0 x1 (i+m) 0
  refine ⟨j+i,?_⟩
  intro k
  rw [Nat.add_assoc,hj _ (by omega),hi]
