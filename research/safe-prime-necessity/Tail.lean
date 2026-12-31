import Stronger

namespace SunTriangular

theorem sharedOrderSix {c : ℤ} {n p b : ℕ}
    (hp : (p:ℤ) ∣ c) (hab : p.Coprime b) (h : sunPowerMod c n (p*b))
    (hn : 9 ≤ n) (hc : c.natAbs.Coprime b)
    (hnp : ¬ ∃ k : ℕ, ord c b = 2^k) : 3*n ≤ b+4 := by
  have hb := Nat.pos_of_mul_pos_left h.1
  have hd := ordPos hc hb
  have hφ := ordDvd.mpr (totientPeriod hc)
  have hlen := tailLength (n := n) (b := b) (k := 1) hp (by omega)
    (by simpa using hab) (by simpa using h)
  have hlt := Nat.totient_lt b (by omega)
  have hle := Nat.le_of_dvd (Nat.totient_pos.mpr hb) hφ
  obtain ⟨k,u,hu,he⟩ := Nat.exists_eq_two_pow_mul_odd hd.ne'
  have hu1 : u ≠ 1 := fun e => hnp ⟨k,by rw [he,e,mul_one]⟩
  obtain ⟨a,ha⟩ := hu
  let v := 2^k
  have hv : 0 < v := by unfold v; positivity
  have eq : ord c b = (2*a+1)*v := by rw [he,ha,mul_comm]
  have e : c^((2*a+1)*v) ≡ 1 [ZMOD (b:ℤ)] := ordDvd.mp (eq ▸ dvd_refl _)
  by_cases hk : k = 0
  · have hv1 : v = 1 := by simp [v,hk]
    have hq : 2*ord c b ≤ b := by
      obtain ⟨q,hq⟩ := hφ
      have hq' : 2 ≤ q := by
        have heven := Nat.totient_even (show 2 < b by omega)
        have pos := Nat.pos_of_mul_pos_left (hq ▸ Nat.totient_pos.mpr hb)
        by_contra! ht
        rw [show q = 1 by omega,mul_one,eq,hv1,mul_one] at hq
        obtain ⟨z,hz⟩ := heven
        omega
      have hm := Nat.mul_le_mul_left (ord c b) hq'
      omega
    by_cases ha' : 1 < a
    · have := sharedFactor hp hab h hv (Or.inl (by omega)) e
      rw [hv1,mul_one] at eq
      omega
    · have e' : c^((2*a+1)*4) ≡ 1 [ZMOD (b:ℤ)] := by
        rw [← show ord c b = 2*a+1 by simpa [hv1] using eq]
        exact ordDvd.mp (dvd_mul_right _ _)
      have := sharedFactor hp hab h (by decide : 0 < 4) (Or.inr (by omega)) e'
      omega
  have hv2 : 2 ≤ v := by
    simpa [v] using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k by omega)
  by_cases ht : v < a ∨ a+1 < v
  · have hh := sharedFactor hp hab h hv ht e
    have hm : 0 ≤ (a-1)*(v-2) := Nat.zero_le _
    rw [eq] at hle
    zify [show 1 ≤ a by omega,hv2] at hm hle hh ⊢
    nlinarith
  · have e' : c^((2*a+1)*(2*v)) ≡ 1 [ZMOD (b:ℤ)] := by
      rw [show (2*a+1)*(2*v) = (2*a+1)*v*2 by ring,pow_mul]
      simpa using e.pow 2
    have hh := sharedFactor hp hab h (by omega) (Or.inr (by omega)) e'
    have hvne : v ≠ 2 := by omega
    have hv4 : 4 ≤ v := by
      have hk2 : 2 ≤ k := by
        by_contra! ht
        have : k = 1 := by omega
        exact hvne (by simp [v,this])
      simpa [v] using Nat.pow_le_pow_right (by decide : 0 < 2) hk2
    have ha' : 3 ≤ a := by omega
    have hm : 0 ≤ (a-3)*(v-4) := Nat.zero_le _
    rw [eq] at hle
    zify [ha',hv4] at hm hle hh ⊢
    nlinarith

theorem sharedUnitSix {c : ℤ} {n p b : ℕ}
    (hp : (p:ℤ) ∣ c) (hp' : 2 ≤ p) (hab : p.Coprime b)
    (h : sunPowerLeast c n (p*b)) (hn : 9 ≤ n)
    (hc : c.natAbs.Coprime b) : 6*n ≤ p*b+8 := by
  have hb := Nat.pos_of_mul_pos_left h.1.1
  have hnp : ¬ ∃ k : ℕ, ord c b = 2^k := by
    rintro ⟨k,eq⟩
    have hd := ordPos hc hb
    have ht := sharedPeriod (k := 1) hp (by simpa using hab) (by simpa using h.1)
      (ordDvd.mp (dvd_refl (ord c b))) hd
    have hlen : n ≤ ord c b := by
      rcases ht with ht|ht
      · exact ht
      · have he : c^(2*ord c b) ≡ 1 [ZMOD (b:ℤ)] := ordDvd.mp (dvd_mul_left _ _)
        have := sharedPeriod (k := 1) hp (by simpa using hab) (by simpa using h.1)
          he (by omega)
        omega
    have hmin := h.2 (powerTwoSeparator hb hc eq (eq ▸ hlen))
    have := Nat.mul_le_mul_right b hp'
    omega
  have := sharedOrderSix hp hab h.1 hn hc hnp
  have := Nat.mul_le_mul_right b hp'
  omega

theorem sharpSharedExample : sunPowerMod 2 11 58 ∧ sunPowerLeast 2 11 47 ∧
    6*11 = 58+8 := by
  refine ⟨compositeSeparatorExample.1, ?_, by decide⟩
  exact least_of_certificate (by decide) (by decide)

theorem fourPair {c : ℤ} {n b i j d : ℕ}
    (hp : 2 ∣ c) (hab : (2^2).Coprime b) (h : sunPowerMod c n (2^2*b))
    (hi : 3 ≤ i) (hij : i < j) (hj : j ≤ n)
    (hd : j*(j-1) = i*(i-1) + 2*d) (he : c^d ≡ 1 [ZMOD (b:ℤ)]) : False := by
  apply h.2 i j (by omega) hij hj
  rw [Nat.cast_mul]
  apply (Int.modEq_and_modEq_iff_modEq_mul (by simpa using hab)).mp
  have hz (l : ℕ) (hl : 3 ≤ l) : sunPowerValue c l ≡ 0 [ZMOD ((2^2:ℕ):ℤ)] := by
    exact tailZero (p := 2) (by simpa using hp) hl
  refine ⟨(hz i hi).trans (hz j (by omega)).symm, ?_⟩
  rw [sunPowerValue, sunPowerValue, hd, Nat.add_mul_div_left _ _ (by decide : 0 < 2), pow_add]
  simpa using (he.mul_left (c^(i*(i-1)/2))).symm

theorem fourFactor {c : ℤ} {n b a v : ℕ}
    (hp : 2 ∣ c) (hab : (2^2).Coprime b) (h : sunPowerMod c n (2^2*b))
    (hv : 0 < v) (ha : v+1 < a ∨ a+2 < v)
    (he : c^((2*a+1)*v) ≡ 1 [ZMOD (b:ℤ)]) : n ≤ a+v := by
  by_contra! hn
  let j := a+v+1
  rcases ha with ha|ha
  · let i := a-v+1
    have hd : j*(j-1) = i*(i-1) + 2*((2*a+1)*v) := by
      unfold i j
      rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
      zify [show v ≤ a by omega]
      ring
    exact fourPair hp hab h (i := i) (j := j) (by unfold i; omega)
      (by unfold i j; omega) (by unfold j; omega) hd he
  · let i := v-a
    have hd : j*(j-1) = i*(i-1) + 2*((2*a+1)*v) := by
      unfold i j
      rw [Nat.add_sub_cancel, Nat.sub_sub]
      zify [show a ≤ v by omega,show a+1 ≤ v by omega]
      ring
    exact fourPair hp hab h (i := i) (j := j) (by unfold i; omega)
      (by unfold i j; omega) (by unfold j; omega) hd he

theorem sharedFourSix {c : ℤ} {n b : ℕ}
    (hp : 2 ∣ c) (hab : (2^2).Coprime b) (h : sunPowerLeast c n (2^2*b))
    (hn : 9 ≤ n) (hc : c.natAbs.Coprime b) : 6*n ≤ 2^2*b := by
  have hb := Nat.pos_of_mul_pos_left h.1.1
  have hd := ordPos hc hb
  have hφ := ordDvd.mpr (totientPeriod hc)
  have hlt := Nat.totient_lt b (by
    have := tailLength (p := 2) (by simpa using hp) (by omega) hab h.1
    omega)
  have hle := Nat.le_of_dvd (Nat.totient_pos.mpr hb) hφ
  have ht := sharedPeriod (p := 2) (by simpa using hp) hab h.1
    (ordDvd.mp (dvd_refl (ord c b))) hd
  have hlen : n ≤ ord c b := by
    rcases ht with ht|ht
    · exact ht
    · have he : c^(3*ord c b) ≡ 1 [ZMOD (b:ℤ)] := ordDvd.mp (dvd_mul_left _ _)
      have := sharedPeriod (p := 2) (by simpa using hp) hab h.1 he (by omega)
      omega
  obtain ⟨k,u,hu,he⟩ := Nat.exists_eq_two_pow_mul_odd hd.ne'
  by_cases hu1 : u = 1
  · have eq : ord c b = 2^k := by simpa [hu1] using he
    have := h.2 (powerTwoSeparator hb hc eq (eq ▸ hlen))
    omega
  obtain ⟨a,ha⟩ := hu
  let v := 2^k
  have hv : 0 < v := by unfold v; positivity
  have eq : ord c b = (2*a+1)*v := by rw [he,ha,mul_comm]
  have e : c^((2*a+1)*v) ≡ 1 [ZMOD (b:ℤ)] := ordDvd.mp (eq ▸ dvd_refl _)
  by_cases hk : k = 0
  · obtain ⟨q,hq⟩ := hφ
    have hq' : 2 ≤ q := by
      have heven := Nat.totient_even (show 2 < b by omega)
      have pos := Nat.pos_of_mul_pos_left (hq ▸ Nat.totient_pos.mpr hb)
      by_contra! ht
      rw [show q = 1 by omega,mul_one,he,hk,pow_zero,one_mul] at hq
      obtain ⟨z,hz⟩ := heven
      omega
    have := Nat.mul_le_mul_left (ord c b) hq'
    omega
  have hv2 : 2 ≤ v := by
    simpa [v] using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k by omega)
  rw [eq] at hle
  by_cases ht' : v+1 < a ∨ a+2 < v
  · have hh := fourFactor hp hab h.1 hv ht' e
    have hm : 0 ≤ (a-1)*(v-2) := Nat.zero_le _
    zify [show 1 ≤ a by omega,hv2] at hm hle hh ⊢
    norm_num
    nlinarith
  · have e' : c^((2*a+1)*(2*v)) ≡ 1 [ZMOD (b:ℤ)] := by
      rw [show (2*a+1)*(2*v) = (2*a+1)*v*2 by ring,pow_mul]
      simpa using e.pow 2
    by_cases hv' : v ≤ 3
    · have hv3 : v ≠ 3 := by
        intro he'
        have : 2 ∣ v := by
          unfold v
          exact dvd_pow_self _ hk
        omega
      have hvEq : v = 2 := by omega
      have hh' := fourFactor hp hab h.1 (a := a) (v := 3*v) (by omega) (Or.inr (by omega))
        (by rw [show (2*a+1)*(3*v) = (2*a+1)*v*3 by ring,pow_mul]; simpa using e.pow 3)
      rw [hvEq] at hle
      omega
    have hh := fourFactor hp hab h.1 (by omega) (Or.inr (by omega)) e'
    have hm : 0 ≤ (a-2)*(v-4) := Nat.zero_le _
    have hv4 : 4 ≤ v := by omega
    zify [show 2 ≤ a by omega,show 4 ≤ v by omega] at hm hle hh ⊢
    norm_num
    nlinarith [show (4:ℤ) ≤ v by exact_mod_cast hv4, show (2:ℤ) ≤ a by exact_mod_cast (show 2 ≤ a by omega)]

end SunTriangular
