import Unified

namespace SunTriangular

theorem nearPrime {c : ℤ} {n p : ℕ} (hp : p.Prime) (hc : c.natAbs.Coprime p)
    (h : sunPowerMod c n p) (hn : 100 ≤ n) (hi : 2*p < 9*n) :
    (∃ k : ℕ, p = 2^k+1) ∨ (∃ k : ℕ, p = 3*2^k+1) ∨
      ∃ q : ℕ, q.Prime ∧ p = 2*q+1 := by
  have hlen := length_le_modulus h
  have he := totientPeriod hc
  rw [Nat.totient_prime hp] at he
  obtain ⟨k,u,hu,eq⟩ := Nat.exists_eq_two_pow_mul_odd (show p-1 ≠ 0 by omega)
  by_cases hu1 : u = 1
  · left
    exact ⟨k,by rw [hu1,mul_one] at eq; omega⟩
  by_cases hu3 : u = 3
  · right; left
    exact ⟨k,by rw [hu3,mul_comm] at eq; omega⟩
  have hk : 1 ≤ k := by
    by_contra! hh
    rw [show k = 0 by omega,pow_zero,one_mul] at eq
    obtain ⟨a,ha⟩ := hu
    obtain ⟨b,hb⟩ := hp.odd_of_ne_two (by omega)
    omega
  have hu5 : 5 ≤ u := by obtain ⟨a,ha⟩ := hu; omega
  have hper : c^(u*2^k) ≡ 1 [ZMOD (p:ℤ)] := by rw [mul_comm,←eq]; exact he
  have hb := factorBound h hu (by positivity) hper
  have hk1 : k = 1 := by
    by_contra hh
    have hv : 4 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ k by omega)
    have ht : 0 ≤ (u-5)*(2^k-4) := Nat.zero_le _
    zify [hu5,hv] at ht
    zify [show 1 ≤ p by omega] at eq
    zify at hb hi hn
    nlinarith
  rw [hk1,pow_one] at eq hper
  by_cases hprime : u.Prime
  · exact Or.inr (Or.inr ⟨u,hprime,by omega⟩)
  have ha := Nat.minFac_prime (show u ≠ 1 by omega)
  let a := u.minFac
  let b := u/a
  have hab : a*b = u := Nat.mul_div_cancel' (Nat.minFac_dvd u)
  have ha2 : 2 ≤ a := ha.two_le
  have hb2 : 2 ≤ b := by
    have hpos : 0 < b := Nat.pos_of_mul_pos_left (hab ▸ (show 0 < u by omega))
    by_contra! hh
    have : b = 1 := by omega
    rw [this,mul_one] at hab
    exact hprime (hab ▸ ha)
  have hba : a ≤ b := Nat.minFac_le_of_dvd hb2 (hab ▸ dvd_mul_left b a)
  have hbo : Odd b := by rw [← hab, Nat.odd_mul] at hu; exact hu.2
  have ha3 : 3 ≤ a := by
    by_contra! hlt
    rw [show a = 2 by omega] at hab
    obtain ⟨w,hw⟩ := hu
    omega
  have hper' : c^(b*(2*a)) ≡ 1 [ZMOD (p:ℤ)] := by
    rw [show b*(2*a) = 2*(a*b) by ring,hab,←eq]
    exact he
  have hbound := factorBound h hbo (by omega) hper'
  have ht : 0 ≤ (a-3)*(b-3) := Nat.zero_le _
  zify [ha3,show 3 ≤ b by omega] at ht
  zify [show 1 ≤ p by omega] at eq
  zify at hbound hab hi hn
  nlinarith

theorem safeAtScale {j p : ℕ} (hj : 20 ≤ 2^j) (h : sunPowerLeast 2 (5*2^j) p)
    (lo : 19*2^j < p) (hi : p < 21*2^j) :
    ∃ q : ℕ, q.Prime ∧ p = 2*q+1 ∧ p.Prime := by
  have hp : p.Prime := by
    by_contra hn
    have := compositeSix (c := 2) (by decide) (by decide) (by decide)
      (by norm_num; omega) h hn
    omega
  have hc : (2:ℤ).natAbs.Coprime p := by
    apply (hp.coprime_iff_not_dvd.mpr _).symm
    intro hd
    have := Nat.le_of_dvd (by decide : 0 < (2:ℤ).natAbs) hd
    omega
  rcases nearPrime hp hc h.1 (by omega) (by omega) with ⟨k,hk⟩|⟨k,hk⟩|⟨q,hq,he⟩
  · by_cases hkj : k ≤ j+4
    · have hh := Nat.pow_le_pow_right (by decide : 0 < 2) hkj
      rw [pow_add] at hh
      norm_num at hh
      omega
    · have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show j+5 ≤ k by omega)
      rw [pow_add] at hh
      norm_num at hh
      omega
  · by_cases hkj : k ≤ j+2
    · have hh := Nat.pow_le_pow_right (by decide : 0 < 2) hkj
      rw [pow_add] at hh
      norm_num at hh
      omega
    · have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show j+3 ≤ k by omega)
      rw [pow_add] at hh
      norm_num at hh
      omega
  · exact ⟨q,hq,he,hp⟩

open Filter Topology

theorem necessarySafePrimes (a : ℕ → ℕ) (ha : ∀ n, 0 < n → sunPowerLeast 2 n (a n))
    (ht : Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ)) atTop (𝓝 4)) :
    ∀ᶠ j : ℕ in atTop, ∃ q : ℕ, q.Prime ∧ (2*q+1).Prime ∧
      19*2^j < 2*q+1 ∧ 2*q+1 < 21*2^j := by
  have hl := ht.eventually (lt_mem_nhds (show (19:ℝ)/5 < 4 by norm_num))
  have hu := ht.eventually (gt_mem_nhds (show (4:ℝ) < 21/5 by norm_num))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hl.and hu)
  filter_upwards [eventually_ge_atTop (max N 20)] with j hj
  have hpow : j < 2^j := Nat.lt_two_pow_self
  have hn : 0 < 5*2^j := by positivity
  obtain ⟨lo,hi⟩ := hN (5*2^j) (by omega)
  have hn' : 0 < ((5*2^j:ℕ):ℝ) := by exact_mod_cast hn
  have l := (lt_div_iff₀ hn').mp lo
  have u := (div_lt_iff₀ hn').mp hi
  push_cast at l u
  have l' : 19*2^j < a (5*2^j) := by
    exact_mod_cast (show (19:ℝ)*2^j < a (5*2^j) by linarith)
  have u' : a (5*2^j) < 21*2^j := by
    exact_mod_cast (show (a (5*2^j):ℝ) < 21*2^j by linarith)
  obtain ⟨q,hq,e,hp⟩ := safeAtScale (by omega) (ha _ hn) l' u'
  exact ⟨q,hq,e ▸ hp,e ▸ l',e ▸ u'⟩

theorem limitRequiresSafePrimes (h : wishpool_target_prop) :
    ∀ᶠ j : ℕ in atTop, ∃ q : ℕ, q.Prime ∧ (2*q+1).Prime ∧
      19*2^j < 2*q+1 ∧ 2*q+1 < 21*2^j := by
  obtain ⟨a,ha,ht⟩ := h 2 (by decide)
  exact necessarySafePrimes a ha ht

end SunTriangular
