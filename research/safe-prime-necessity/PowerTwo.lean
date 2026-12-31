import UndoubledCertificates
import Mathlib.Tactic

namespace SunTriangular

theorem adjacentCollision {c : ℤ} {n m d : ℕ} (h : sunPowerMod c n m)
    (hd : 1 ≤ d) (hdn : d < n) (he : c^d ≡ 1 [ZMOD (m:ℤ)]) : False := by
  have e : (d+1)*(d+1-1)/2 = d*(d-1)/2 + d := by
    have hx : (d+1)*d = d*(d-1) + 2*d := by
      obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
      simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
      ring
    rw [Nat.add_sub_cancel, hx, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
  apply h.2 d (d+1) hd (by omega) (by omega)
  rw [sunPowerValue, sunPowerValue, e, pow_add]
  simpa using (he.mul_left (c^(d*(d-1)/2))).symm

theorem oddBase {c : ℤ} (ho : c % 2 = 1) (h1 : ¬ c ≡ 3 [ZMOD 8])
    (h2 : ¬ -c ≡ 3 [ZMOD 8]) : c^2 ≡ 1 [ZMOD 16] := by
  unfold Int.ModEq at *
  have hc : c % 8 = 1 ∨ c % 8 = 7 := by omega
  rcases hc with hc|hc
  · have h : c = 8*(c/8)+1 := by omega
    rw [h]
    ring_nf
    omega
  · have h : c = 8*(c/8)+7 := by omega
    rw [h]
    ring_nf
    omega

theorem oddLift {c : ℤ} (h : c^2 ≡ 1 [ZMOD 16]) (k : ℕ) :
    c^(2^(k+1)) ≡ 1 [ZMOD (2^(k+4):ℤ)] := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [pow_succ 2 (k+1), pow_mul]
    rw [Int.modEq_iff_dvd] at ih ⊢
    obtain ⟨z,hz⟩ := ih
    rw [show k+1+4 = k+4+1 by omega, pow_succ]
    refine ⟨z - 2^(k+3)*z^2, ?_⟩
    have e : c^(2^(k+1)) = 1 - 2^(k+4)*z := by linarith
    rw [e, show 2^(k+4) = (2:ℤ)^(k+3)*2 by exact pow_succ _ _]
    ring

theorem oddPowerBound {c : ℤ} {n k : ℕ} (hn : 4 ≤ n)
    (ho : c % 2 = 1) (h1 : ¬ c ≡ 3 [ZMOD 8]) (h2 : ¬ -c ≡ 3 [ZMOD 8])
    (h : sunPowerMod c n (2^k)) : 8*n ≤ 2^k := by
  have hbase := oddBase ho h1 h2
  by_cases hk : k < 4
  · exfalso
    apply adjacentCollision h (d := 2) (by omega) (by omega)
    push_cast
    exact hbase.of_dvd (pow_dvd_pow (2:ℤ) (show k ≤ 4 by omega))
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ k by omega)
  rw [add_comm 4 j] at h ⊢
  have hi : n ≤ 2^(j+1) := by
    by_contra! he
    apply adjacentCollision h (d := 2^(j+1)) (by exact Nat.one_le_pow _ _ (by decide)) he
    push_cast
    exact oddLift hbase j
  rw [show 2^(j+4) = 8 * 2^(j+1) by ring]
  exact Nat.mul_le_mul_left _ hi

theorem divisorCollision {c : ℤ} {n p k : ℕ} (hn : 2 ≤ n) (he : (p:ℤ) ∣ c)
    (hk : k ≤ (n-1)*(n-1-1)/2) (h : sunPowerMod c n (p^k)) : False := by
  have hz (j : ℕ) (hj : k ≤ j*(j-1)/2) :
      sunPowerValue c j ≡ 0 [ZMOD ((p^k:ℕ):ℤ)] := by
    rw [sunPowerValue, Int.modEq_zero_iff_dvd]
    push_cast
    exact (pow_dvd_pow (p:ℤ) hj).trans (pow_dvd_pow_of_dvd he _)
  have ht : (n-1)*(n-1-1)/2 ≤ n*(n-1)/2 := by
    gcongr <;> omega
  exact h.2 (n-1) n (by omega) (by omega) le_rfl
    ((hz _ hk).trans (hz _ (hk.trans ht)).symm)

theorem divisorPowerBound {c : ℤ} {n p k : ℕ} (hn : 5 ≤ n) (hp : 2 ≤ p) (he : (p:ℤ) ∣ c)
    (h : sunPowerMod c n (p^k)) : 8*n ≤ p^k := by
  have hk : (n-1)*(n-1-1)/2 < k := by
    by_contra! hb
    exact divisorCollision (by omega : 2 ≤ n) he hb h
  have ht : n ≤ (n-1)*(n-1-1)/2 := by
    have hp : 2*n ≤ (n-1)*(n-1-1) := by
      have h₁ : 0 ≤ (n-5)*(n-2) := Nat.zero_le _
      rw [Nat.sub_sub]
      zify [show 5 ≤ n by omega, show 2 ≤ n by omega, show 1 ≤ n by omega] at h₁ ⊢
      nlinarith
    omega
  have hb (j : ℕ) (hj : 6 ≤ j) : 8*j ≤ 2^j := by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j hj ih => rw [pow_succ]; omega
  exact ((Nat.mul_le_mul_left _ (ht.trans hk.le)).trans (hb k (by omega))).trans
    (Nat.pow_le_pow_left hp k)

theorem noSmallPowerTwo {c : ℤ} {n k : ℕ} (hc : 1 < |c|)
    (h₁ : ¬ c ≡ 3 [ZMOD 8]) (h₂ : ¬ -c ≡ 3 [ZMOD 8])
    (hn : c.natAbs + 1 < n) (h : sunPowerLeast c n (2^k)) :
    8*n ≤ 2^k := by
  have hn' : 4 ≤ n := by
    have : 1 < c.natAbs := by exact_mod_cast (show (1:ℤ) < (c.natAbs:ℤ) by simpa using hc)
    omega
  by_cases hsmall : n ≤ 8
  · obtain ⟨m,hm,hp⟩ := prime_through_eight hc h₁ h₂ hn hsmall
    have e := h.unique hm
    rw [← e] at hp
    have hk := Nat.Prime.eq_one_of_pow hp
    have hb := length_le_modulus h.1
    rw [hk] at hb
    norm_num at hb
    omega
  by_cases he : 2 ∣ c
  · exact divisorPowerBound (by omega) (by decide) (by simpa using he) h.1
  · exact oddPowerBound hn' (by omega) h₁ h₂ h.1

theorem excludePowerTwo {c : ℤ} {n k m : ℕ} (hc : 1 < |c|)
    (h₁ : ¬ c ≡ 3 [ZMOD 8]) (h₂ : ¬ -c ≡ 3 [ZMOD 8])
    (hn : c.natAbs + 1 < n) (h : sunPowerLeast c n (2^k))
    (hs : sunPowerMod c n m) (hm : m < 8*n) : False :=
  (not_lt_of_ge ((noSmallPowerTwo hc h₁ h₂ hn h).trans (h.2 hs))) hm

end SunTriangular
