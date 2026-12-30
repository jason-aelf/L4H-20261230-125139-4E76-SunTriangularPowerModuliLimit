import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Order.Bounds.Defs
import Mathlib.Topology.Instances.Real.Lemmas

def sunPowerValue (c : ℤ) (k : ℕ) : ℤ :=
  c ^ (k * (k - 1) / 2)

def sunPowerMod (c : ℤ) (n m : ℕ) : Prop :=
  0 < m ∧ ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ n →
    ¬ sunPowerValue c i ≡ sunPowerValue c j [ZMOD (m : ℤ)]

def sunPowerLeast (c : ℤ) (n m : ℕ) : Prop :=
  IsLeast {d : ℕ | sunPowerMod c n d} m

def wishpool_target_prop : Prop :=
  ∀ c : ℤ, 1 < |c| →
    ∃ a : ℕ → ℕ, (∀ n : ℕ, 0 < n → sunPowerLeast c n (a n)) ∧
      Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ))
        Filter.atTop (nhds (4 : ℝ))
