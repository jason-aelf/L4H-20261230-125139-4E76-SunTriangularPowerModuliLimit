import UndoubledCore
import Mathlib.Tactic

namespace SunTriangular

private def triangle (k : ℕ) := k * (k - 1) / 2

private theorem triangle_succ {k : ℕ} (hk : 1 ≤ k) :
    triangle (k + 1) = triangle k + k := by
  have he : (k + 1) * k = k * (k - 1) + 2 * k := by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
    ring
  unfold triangle
  rw [Nat.add_sub_cancel, he, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

private theorem triangle_strict : StrictMonoOn triangle (Set.Ici 1) := by
  intro i hi j _ hij
  have hi' : 1 ≤ i := hi
  induction j with
  | zero => omega
  | succ j ih =>
    have hj : 1 ≤ j := by omega
    change triangle i < triangle (j + 1)
    rw [triangle_succ hj]
    rcases lt_or_eq_of_le (show i ≤ j by omega) with h | rfl
    · have hl := ih (show 1 ≤ j from hj) h
      omega
    · omega

theorem separator {c : ℤ} (hc : 1 < c.natAbs) (n : ℕ) :
    sunPowerMod c n (2 * c.natAbs ^ triangle n + 1) := by
  refine ⟨by omega, ?_⟩
  intro i j hi hij hj hmod
  have ht : triangle i < triangle j := triangle_strict hi (by omega : 1 ≤ j) hij
  have htn : triangle j ≤ triangle n := by
    rcases lt_or_eq_of_le hj with h | rfl
    · exact (triangle_strict (by omega : 1 ≤ j) (by omega : 1 ≤ n) h).le
    · rfl
  have habs (k : ℕ) : (sunPowerValue c k).natAbs = c.natAbs ^ triangle k := by
    simp [sunPowerValue, triangle, Int.natAbs_pow]
  have hdiff : sunPowerValue c j - sunPowerValue c i ≠ 0 := by
    intro hz
    have he := congrArg Int.natAbs (sub_eq_zero.mp hz)
    rw [habs, habs] at he
    exact (pow_lt_pow_right₀ hc ht).ne he.symm
  have hu : c.natAbs ^ triangle i ≤ c.natAbs ^ triangle n :=
    pow_le_pow_right₀ hc.le (ht.le.trans htn)
  have hv : c.natAbs ^ triangle j ≤ c.natAbs ^ triangle n :=
    pow_le_pow_right₀ hc.le htn
  have hsmall : (sunPowerValue c j - sunPowerValue c i).natAbs <
      2 * c.natAbs ^ triangle n + 1 := by
    have h := Int.natAbs_add_le (sunPowerValue c j) (-sunPowerValue c i)
    rw [Int.natAbs_neg, habs, habs] at h
    change (sunPowerValue c j - sunPowerValue c i).natAbs ≤ _ at h
    omega
  have hbig := Int.natAbs_le_of_dvd_ne_zero hmod.dvd hdiff
  simp only [Int.natAbs_natCast] at hbig
  omega

theorem least_exists {c : ℤ} (hc : 1 < c.natAbs) (n : ℕ) :
    ∃ m, sunPowerLeast c n m := by
  classical
  have h : ∃ m, sunPowerMod c n m := ⟨_, separator hc n⟩
  exact ⟨Nat.find h, Nat.find_spec h, fun _ hm => Nat.find_min' h hm⟩

end SunTriangular

namespace SunTriangular

private def residue (c : ℤ) (m : ℕ) (hm : 0 < m) (k : ℕ) : Fin m :=
  ⟨(sunPowerValue c k % (m : ℤ)).toNat, by
    have hpos : (0 : ℤ) < m := by exact_mod_cast hm
    have hnonneg := Int.emod_nonneg (sunPowerValue c k) (ne_of_gt hpos)
    have hlt := Int.emod_lt_of_pos (sunPowerValue c k) hpos
    omega⟩

private theorem residue_congr {c : ℤ} {m k : ℕ} (hm : 0 < m) {a : ℤ}
    (h : (residue c m hm k : ℕ) = (a % (m : ℤ)).toNat) :
    sunPowerValue c k ≡ a [ZMOD (m : ℤ)] := by
  have hpos : (0 : ℤ) < m := by exact_mod_cast hm
  have h₁ := Int.emod_nonneg (sunPowerValue c k) (ne_of_gt hpos)
  have h₂ := Int.emod_nonneg a (ne_of_gt hpos)
  change (sunPowerValue c k % (m : ℤ)).toNat = _ at h
  change sunPowerValue c k % (m : ℤ) = _
  omega

private theorem residues_injective {c : ℤ} {n m : ℕ} (h : sunPowerMod c n m) :
    Function.Injective (fun i : Fin n => residue c m h.1 (i.val + 1)) := by
  intro i j he
  have hm := residue_congr h.1 (congrArg Fin.val he)
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with hlt | heq | hgt
  · exact False.elim (h.2 _ _ (by omega) (by omega) (by omega) hm)
  · exact heq
  · exact False.elim (h.2 _ _ (by omega) (by omega) (by omega) hm.symm)

theorem length_le_modulus {c : ℤ} {n m : ℕ} (h : sunPowerMod c n m) : n ≤ m := by
  simpa using Fintype.card_le_of_injective _ (residues_injective h)

theorem length_lt_modulus {c : ℤ} {n m : ℕ} (hn : 3 ≤ n) (h : sunPowerMod c n m) :
    n < m := by
  by_contra! hle
  have he : n = m := le_antisymm (length_le_modulus h) hle
  subst m
  have hs := Finite.surjective_of_injective (residues_injective h)
  obtain ⟨i, hi⟩ := hs ⟨0, by omega⟩
  obtain ⟨j, hj⟩ := hs ⟨n - 1, by omega⟩
  have hz : sunPowerValue c (i.val+1) ≡ 0 [ZMOD (n : ℤ)] :=
    residue_congr h.1 (by simpa using congrArg Fin.val hi)
  have hn₁ : (0 : ℤ) < n := by omega
  have hneg : (-1 : ℤ) % (n : ℤ) = (n : ℤ) - 1 := by
    rw [← Int.emod_eq_of_lt (show 0 ≤ (n : ℤ) - 1 by omega)
      (show (n : ℤ) - 1 < n by omega)]
    rw [show (n : ℤ) - 1 = -1 + n by ring, Int.add_emod_right]
  have hm' : sunPowerValue c (j.val+1) ≡ -1 [ZMOD (n : ℤ)] :=
    residue_congr h.1 (by rw [hneg]; simpa using congrArg Fin.val hj)
  have hi' : 0 < i.val := by
    by_contra! hh
    have hi0 : i.val = 0 := by omega
    simp [hi0, sunPowerValue, Int.ModEq, Int.emod_eq_of_lt (show (0 : ℤ) ≤ 1 by decide)
      (show (1 : ℤ) < n by omega)] at hz
  let a := triangle (i.val+1)
  let b := triangle (j.val+1)
  have ha : 0 < a := by
    change triangle 1 < triangle (i.val+1)
    exact triangle_strict (by omega : 1 ≤ (1 : ℕ)) (by omega : 1 ≤ i.val + 1)
      (by omega)
  change c ^ a ≡ 0 [ZMOD (n : ℤ)] at hz
  change c ^ b ≡ -1 [ZMOD (n : ℤ)] at hm'
  have hzero : c ^ (b * (2*a)) ≡ 0 [ZMOD (n : ℤ)] := by
    have hb : 0 < b := by
      by_contra! hh
      have hb0 : b = 0 := by omega
      simp [hb0, Int.ModEq, hneg, Int.emod_eq_of_lt (show (0 : ℤ) ≤ 1 by decide)
        (show (1 : ℤ) < n by omega)] at hm'
      omega
    have hc := hz.pow (2*b)
    rw [← pow_mul, zero_pow (by omega : 2*b ≠ 0)] at hc
    convert hc using 2
    ring
  have hone : c ^ (b * (2*a)) ≡ 1 [ZMOD (n : ℤ)] := by
    have hc := hm'.pow (2*a)
    rw [← pow_mul, pow_mul (-1 : ℤ) 2 a] at hc
    simpa using hc
  have hh := hzero.symm.trans hone
  simp [Int.ModEq, Int.emod_eq_of_lt (show (0 : ℤ) ≤ 1 by decide)
    (show (1 : ℤ) < n by omega)] at hh

end SunTriangular

namespace SunTriangular

theorem least_bounds {c : ℤ} {n m : ℕ} (hc : 1 < c.natAbs)
    (hn : 3 ≤ n) (hm : sunPowerLeast c n m) :
    n < m ∧ m ≤ 2 * c.natAbs ^ (n * (n - 1) / 2) + 1 :=
  ⟨length_lt_modulus hn hm.1, hm.2 (separator hc n)⟩

end SunTriangular

namespace SunTriangular

private theorem pow_dvd_pow_nat (base a b : ℕ) (hab : a ≤ b) :
    base ^ a ∣ base ^ b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  exact ⟨base ^ d, by rw [pow_add]⟩

theorem base_power_separator {c : ℤ} (hc : 1 < c.natAbs) (n : ℕ) :
    sunPowerMod c n (c.natAbs ^ (triangle (n - 1) + 1)) := by
  refine ⟨by positivity, ?_⟩
  intro i j hi hij hj hmod
  have ht : triangle i < triangle j := triangle_strict hi (by omega : 1 ≤ j) hij
  have hti : triangle i ≤ triangle (n - 1) := by
    rcases lt_or_eq_of_le (show i ≤ n - 1 by omega) with h | h
    · exact (triangle_strict hi (by omega : 1 ≤ n - 1) h).le
    · rw [h]
  have hm : ((c.natAbs ^ (triangle i + 1) : ℕ) : ℤ) ∣
      sunPowerValue c j - sunPowerValue c i := by
    exact (Int.natCast_dvd_natCast.mpr (pow_dvd_pow_nat _ _ _ (by omega))).trans hmod.dvd
  have hright : ((c.natAbs ^ (triangle i + 1) : ℕ) : ℤ) ∣ sunPowerValue c j := by
    apply Int.natCast_dvd.mpr
    rw [show (sunPowerValue c j).natAbs = c.natAbs ^ triangle j by
      simp [sunPowerValue, triangle, Int.natAbs_pow]]
    exact pow_dvd_pow_nat _ _ _ ht
  have hleft := Int.natCast_dvd.mp (dvd_sub hright hm)
  rw [sub_sub_cancel, show (sunPowerValue c i).natAbs = c.natAbs ^ triangle i by
    simp [sunPowerValue, triangle, Int.natAbs_pow]] at hleft
  have hle := Nat.le_of_dvd (by positivity : 0 < c.natAbs ^ triangle i) hleft
  exact (not_le_of_gt (pow_lt_pow_right₀ hc (Nat.lt_succ_self (triangle i)))) hle

theorem least_base_power_bound {c : ℤ} {n m : ℕ}
    (hc : 1 < c.natAbs) (hm : sunPowerLeast c n m) :
    m ≤ c.natAbs ^ ((n - 1) * (n - 1 - 1) / 2 + 1) :=
  hm.2 (base_power_separator hc n)

theorem base_power_separator_iff {c : ℤ} (hc : 1 < c.natAbs) {n : ℕ}
    (hn : 2 ≤ n) (e : ℕ) :
    sunPowerMod c n (c.natAbs ^ e) ↔ triangle (n - 1) < e := by
  constructor
  · intro h
    by_contra! he
    have hzero (k : ℕ) (hk : e ≤ triangle k) :
        sunPowerValue c k ≡ 0 [ZMOD ((c.natAbs ^ e : ℕ) : ℤ)] := by
      apply Int.modEq_zero_iff_dvd.mpr
      apply Int.natCast_dvd.mpr
      rw [show (sunPowerValue c k).natAbs = c.natAbs ^ triangle k by
        simp [sunPowerValue, triangle, Int.natAbs_pow]]
      exact pow_dvd_pow_nat _ _ _ hk
    have ht : triangle (n - 1) < triangle n :=
      triangle_strict (show 1 ≤ n - 1 by omega) (show 1 ≤ n by omega) (by omega)
    exact h.2 (n - 1) n (by omega) (by omega) le_rfl
      ((hzero _ he).trans (hzero _ (he.trans ht.le)).symm)
  · intro he
    obtain ⟨_, hsep⟩ := base_power_separator hc n
    refine ⟨by positivity, fun i j hi hij hj hm => hsep i j hi hij hj ?_⟩
    exact hm.of_dvd (Int.natCast_dvd_natCast.mpr (pow_dvd_pow_nat _ _ _ he))

end SunTriangular
