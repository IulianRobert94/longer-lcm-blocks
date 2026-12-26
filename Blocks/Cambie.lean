import Blocks.Compare

/-!
The two definitions reproduce the statement in Google DeepMind's formal-papers-2024,
arxiv/2410.09138/Papers/arxiv_2410_09138/IntroExamples.lean, lines 74–75 and 166–169,
at revision 386f845dce130a8604f86e8df99303918c544a9f. See NOTICE for attribution.
The namespace is local. The proofs below are independent.
-/

namespace Blocks

def consecLcm (x k : ℕ) : ℕ :=
  (Finset.Ico x (x + k)).lcm id

def StrongerConsecutiveLcmConjecture : Prop :=
  ∀ C : ℕ, 1 ≤ C →
    ∃ k x y : ℕ, 1 ≤ k ∧ 0 < x ∧ x < y ∧ x + k < y ∧
      consecLcm x k > consecLcm y (k + C)

theorem block_eq (x k : ℕ) : block x k = consecLcm x k := by
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd_iff.mpr
    intro i hi
    have := Finset.mem_range.mp hi
    exact Finset.dvd_lcm (f := id) (Finset.mem_Ico.mpr
      (show x ≤ x+i ∧ x+i < x+k by omega))
  · apply Finset.lcm_dvd_iff.mpr
    intro i hi
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hi
    have hd := Finset.dvd_lcm (f := fun j => x+j)
      (show i-x ∈ Finset.range k from Finset.mem_range.mpr (by omega))
    change x+(i-x) ∣ block x k at hd
    rw [Nat.add_sub_of_le hl] at hd
    exact hd

theorem strongerConsecutiveLcmConjecture : StrongerConsecutiveLcmConjecture := by
  intro C hC
  obtain ⟨k,x,y,hk,hx,hxy,hs,h⟩ := cambie_conjecture_two C hC
  rw [block_eq, block_eq] at h
  exact ⟨k,x,y,hk,hx,hxy,hs,h⟩

end Blocks
