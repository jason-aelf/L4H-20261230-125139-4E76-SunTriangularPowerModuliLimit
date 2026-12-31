import Density
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

namespace SunTriangular

theorem baseTwoSafe {n p : ℕ} (hn : 100 ≤ n) (h : sunPowerLeast 2 n p)
    (hi : 2*p < 9*n) : ∃ q : ℕ, q.Prime ∧ p = 2*q+1 ∧ p.Prime := by
  have hp : p.Prime := by
    by_contra hn'
    have := compositeSix (c := 2) (by decide) (by decide) (by decide)
      (by norm_num; omega) h hn'
    omega
  have hl := length_le_modulus h.1
  have hc : (2:ℤ).natAbs.Coprime p := by
    apply (hp.coprime_iff_not_dvd.mpr _).symm
    intro hd
    have := Nat.le_of_dvd (by decide : 0 < (2:ℤ).natAbs) hd
    omega
  rcases nearPrime hp hc h.1 hn hi with ⟨k,hk⟩|⟨k,hk⟩|⟨q,hq,he⟩
  · have hk6 : 6 ≤ k := by
      by_contra! hh
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 5 by omega)
      norm_num at this
      omega
    have hpow : 10*k ≤ 2^k := by
      clear hi hk hl hc hp h
      induction k,hk6 using Nat.le_induction with
      | base => decide
      | succ k hk ih => rw [pow_succ]; omega
    have he : (2:ℤ)^(2*k) ≡ 1 [ZMOD (p:ℤ)] := by
      rw [mul_comm,pow_mul,Int.modEq_iff_dvd]
      have hx : (p:ℤ) = 2^k+1 := by exact_mod_cast hk
      rw [hx]
      exact ⟨1-2^k,by ring⟩
    exact (adjacentCollision h.1 (by omega) (by omega) he).elim
  · have hk3 : 3 ≤ k := by
      by_contra! hh
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 2 by omega)
      norm_num at this
      omega
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [pow_succ] at hk
    have hp8 : p % 8 = 1 := by
      have hd : 4 ∣ 2^j := pow_dvd_pow 2 (show 2 ≤ j by omega)
      omega
    let _ : Fact p.Prime := ⟨hp⟩
    have hsq := (ZMod.exists_sq_eq_two_iff (show p ≠ 2 by omega)).mpr (Or.inl hp8)
    have h2 : (2:ZMod p) ≠ 0 := by
      intro he
      have := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using he)
      have := Nat.le_of_dvd (by decide : 0 < 2) this; omega
    have he : (2:ℤ)^(3*2^j) ≡ 1 [ZMOD (p:ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff _ _ p,Int.cast_pow,Int.cast_one,Int.cast_ofNat,
        show 3*2^j = p/2 by omega]
      exact (ZMod.euler_criterion p h2).mp hsq
    have hb := factorBound h.1 (by decide : Odd 3) (by positivity) he
    omega
  · exact ⟨q,hq,he,hp⟩

open Filter Topology

def safeSpacing : Prop :=
  ∀ b : ℝ, 4 < b → ∀ᶠ n : ℕ in atTop,
    ∃ q : ℕ, q.Prime ∧ (2*q+1).Prime ∧ 4*n ≤ 2*q+2 ∧ (↑(2*q+1 : ℕ) : ℝ) < b*n

theorem baseTwoLower {n p : ℕ} (hn : 100 ≤ n) (h : sunPowerLeast 2 n p) :
    4*n ≤ p+7 := by
  by_cases hi : 2*p < 9*n
  · obtain ⟨q,hq,eq,hp⟩ := baseTwoSafe hn h hi
    have hc : (2:ℤ).natAbs.Coprime p := by
      apply (hp.coprime_iff_not_dvd.mpr _).symm
      intro hd
      have := Nat.le_of_dvd (by decide : 0 < (2:ℤ).natAbs) hd
      have := length_le_modulus h.1
      omega
    have he := totientPeriod hc
    rw [Nat.totient_prime hp,show p-1 = q*2 by omega] at he
    have hq2 := hq.two_le
    have hqodd := hq.odd_of_ne_two (by have := length_le_modulus h.1; omega)
    have := factorBound h.1 hqodd (by decide : 0 < 2) he
    omega
  · omega

theorem spacingNecessary (a : ℕ → ℕ) (ha : ∀ n, 0 < n → sunPowerLeast 2 n (a n))
    (ht : Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ)) atTop (𝓝 4)) : safeSpacing := by
  intro b hb
  let d := min ((4+b)/2) (9/2)
  have hd : 4 < d := lt_min (by linarith) (by norm_num)
  have hd9 : d ≤ 9/2 := min_le_right _ _
  have hdb : d < b := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hd))
  have hsmall := (tendsto_const_div_atTop_nhds_zero_nat (2*d)).eventually
    (gt_mem_nhds (show 0 < b-d by linarith))
  filter_upwards [eventually_ge_atTop (max N 100),hsmall] with n hn hs
  have hpos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hpos' : 0 < ((n+2:ℕ):ℝ) := by positivity
  have hupper := (div_lt_iff₀ hpos').mp (hN (n+2) (by omega))
  have hgap := (div_lt_iff₀ hpos).mp hs
  push_cast at hupper
  have hi : 2*a (n+2) < 9*(n+2) := by
    have hx := mul_le_mul_of_nonneg_right hd9 (show 0 ≤ (n:ℝ)+2 by positivity)
    exact_mod_cast (show 2*(a (n+2):ℝ) < 9*((n:ℝ)+2) by linarith)
  have hm := ha (n+2) (by omega)
  obtain ⟨q,hq,eq,hp⟩ := baseTwoSafe (by omega) hm hi
  have hl := baseTwoLower (by omega) hm
  refine ⟨q,hq,eq ▸ hp,by omega,?_⟩
  rw [← eq]
  linarith

theorem spacingSufficient (a : ℕ → ℕ) (ha : ∀ n, 0 < n → sunPowerLeast 2 n (a n))
    (hs : safeSpacing) :
    Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ)) atTop (𝓝 4) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    have hsmall := (tendsto_const_div_atTop_nhds_zero_nat (7:ℝ)).eventually
      (gt_mem_nhds (show 0 < 4-b by linarith))
    filter_upwards [eventually_ge_atTop 100,hsmall] with n hn hx
    have hpos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hg := (div_lt_iff₀ hpos).mp hx
    have hl := baseTwoLower hn (ha n (by omega))
    have hl' : 4*(n:ℝ) ≤ a n + 7 := by exact_mod_cast hl
    exact (lt_div_iff₀ hpos).mpr (by linarith)
  · intro b hb
    filter_upwards [eventually_ge_atTop 100,hs b hb] with n hn hq
    obtain ⟨q,hq,hp,hl,hu⟩ := hq
    have hm := ha n (by omega)
    have hle := hm.2 (safePrimeSeparator hp hq rfl (by omega) (by decide) (by norm_num; omega))
    have hpos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    exact (div_lt_iff₀ hpos).mpr ((Nat.cast_le.mpr hle).trans_lt hu)

theorem baseTwoEquivalence :
    (∃ a : ℕ → ℕ, (∀ n, 0 < n → sunPowerLeast 2 n (a n)) ∧
      Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ)) atTop (𝓝 4)) ↔ safeSpacing := by
  constructor
  · rintro ⟨a,ha,ht⟩
    exact spacingNecessary a ha ht
  · intro hs
    choose a ha using fun n => least_exists (c := 2) (by decide) n
    exact ⟨a,fun n _ => ha n,spacingSufficient a (fun n _ => ha n) hs⟩

theorem fullLimitRequiresSpacing (h : wishpool_target_prop) : safeSpacing :=
  baseTwoEquivalence.mp (h 2 (by decide))

end SunTriangular
