import Blocks.LCM

open Finset Real
open ArithmeticFunction hiding log id
open scoped Chebyshev
noncomputable section
namespace Blocks

def remFrac (p x : ℕ) : ℝ := ((x % p : ℕ) : ℝ) / p

theorem remFrac_interval (x : ℕ) {p : ℕ} (hp : 0 < p) :
    0 ≤ remFrac p x ∧ remFrac p x < 1 := by
  refine ⟨by unfold remFrac; positivity, (div_lt_one (by positivity : 0 < (p : ℝ))).mpr ?_⟩
  exact_mod_cast Nat.mod_lt x hp

theorem f_eq (k n : ℕ) {p : ℕ} (hp : 0 < p) :
    f k p n = remFrac p n - remFrac p (n+k) := by
  have hoff : p * hits k p n + (n+k) % p = k + n % p := by
    have hu := Nat.div_add_mod (n+k) p
    rw [← hits_div, Nat.mul_add] at hu
    have hl := Nat.div_add_mod n p
    omega
  have hc : (p : ℝ) * hits k p n + ((n+k) % p : ℕ) = (k : ℝ) + (n % p : ℕ) := by
    exact_mod_cast hoff
  unfold f remFrac
  have hp' : (p : ℝ) ≠ 0 := by positivity
  field_simp
  linarith

theorem f_abs_le (k n : ℕ) {p : ℕ} (hp : 0 < p) : |f k p n| ≤ 1 := by
  rw [f_eq k n hp]
  obtain ⟨h,h'⟩ := remFrac_interval n hp
  obtain ⟨hu,hu'⟩ := remFrac_interval (n+k) hp
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem f_period (k n i : ℕ) {p : ℕ} (hp : 0 < p) : f k p (n+i*p) = f k p n := by
  rw [f_eq k _ hp, f_eq k _ hp, add_right_comm n (i*p) k]
  simp only [remFrac, Nat.add_mul_mod_self_right]

theorem remFrac_sum (t : ℕ) {p q : ℕ} (hp : 0 < p) (h : Nat.Coprime p q) :
    (∑ i ∈ range p, remFrac p (t + i*q)) = ∑ r ∈ range p, (r : ℝ) / p := by
  let a := fun i : ℕ => (t+i*q) % p
  have hi : Set.InjOn a (range p : Set ℕ) := by
    intro i hi j hj hij
    have he : i*q ≡ j*q [MOD p] := Nat.ModEq.add_left_cancel' t hij
    exact (he.cancel_right_of_coprime h.gcd_eq_one).eq_of_lt_of_lt
      (mem_range.mp hi) (mem_range.mp hj)
  have he : (range p).image a = range p := by
    refine eq_of_subset_of_card_le ?_ (card_image_of_injOn hi).ge
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (Nat.mod_lt _ hp)
  exact (sum_image (g := a) (f := fun r : ℕ => (r : ℝ) / p) hi).symm.trans
    (congrArg (fun s : Finset ℕ => ∑ r ∈ s, (r : ℝ) / p) he)

theorem f_progression (t k : ℕ) {p q : ℕ} (hp : 0 < p) (h : Nat.Coprime p q) :
    (∑ i ∈ range p, f k p (t + i*q)) = 0 := by
  simp_rw [fun n => f_eq k n hp, add_right_comm t (_ * q) k]
  rw [sum_sub_distrib, remFrac_sum t hp h, remFrac_sum (t+k) hp h, sub_self]

theorem mul_range_sum (g : ℕ → ℝ) (p q : ℕ) :
    (∑ i ∈ range (p*q), g i) = ∑ i ∈ range p, ∑ j ∈ range q, g (i*q+j) := by
  induction p with
  | zero => simp
  | succ p ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

theorem cross_period (t k : ℕ) {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h : Nat.Coprime p q) :
    (∑ i ∈ range (p*q), f k p (t+i) * f k q (t+i)) = 0 := by
  rw [mul_range_sum, sum_comm]
  apply sum_eq_zero
  intro j _
  simp_rw [← add_assoc, add_right_comm t (_ * q) j, fun i => f_period k (t+j) i hq]
  rw [← sum_mul, f_progression (t+j) k hp h, zero_mul]

theorem sum_partial_abs (g : ℕ → ℝ) {p : ℕ} (hp : 0 < p)
    (hg : ∀ t, (∑ i ∈ range p, g (t+i)) = 0) (hb : ∀ i, |g i| ≤ 1)
    (t L : ℕ) : |∑ i ∈ range L, g (t+i)| ≤ p := by
  have hz : (∑ i ∈ range (L/p*p), g (t+i)) = 0 := by
    rw [mul_range_sum]
    apply sum_eq_zero
    intro j _
    simp_rw [← add_assoc]
    exact hg _
  have split := sum_range_add (fun i => g (t+i)) (L/p*p) (L%p)
  rw [Nat.div_add_mod', hz, zero_add] at split
  rw [split]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans (sum_le_card_nsmul _ _ 1 (fun _ _ => hb _))
  simp only [card_range, nsmul_eq_mul, mul_one]
  exact_mod_cast (Nat.mod_lt L hp).le

theorem mean_bound (t k L : ℕ) {p : ℕ} (hp : 0 < p) :
    |∑ i ∈ range L, f k p (t+i)| ≤ p := by
  apply sum_partial_abs _ hp _ (fun n => f_abs_le k n hp)
  intro x
  simpa only [mul_one] using f_progression x k hp (Nat.coprime_one_right p)

theorem cross_bound (t k L : ℕ) {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h : Nat.Coprime p q) :
    |∑ i ∈ range L, f k p (t+i) * f k q (t+i)| ≤ (p:ℝ) * q := by
  rw [← Nat.cast_mul]
  apply sum_partial_abs (fun u => f k p u * f k q u) (Nat.mul_pos hp hq)
    (fun s => cross_period s k hp hq h)
  intro i
  rw [abs_mul]
  simpa only [one_mul] using mul_le_mul (f_abs_le k i hp) (f_abs_le k i hq)
    (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)

end Blocks
