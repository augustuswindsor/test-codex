import Mathlib

namespace OMA.S_oeis_a398551

def IsIsolated (p : ℕ) : Prop := p.Prime ∧ ¬ (p - 2).Prime ∧ ¬ (p + 2).Prime

end OMA.S_oeis_a398551

namespace A398551

open OMA.S_oeis_a398551

private theorem composite_of_factor {d a : ℕ} (hd : 1 < d) (hda : d < a)
    (hdiv : d ∣ a) : ¬ a.Prime := by
  intro ha
  rcases (Nat.dvd_prime ha).mp hdiv with h | h <;> omega

/-- Every odd isolated prime occurs as the least isolated summand at arbitrarily large even totals. -/
theorem least_summand_recurs {p : ℕ} (hp : IsIsolated p) (hp2 : 2 < p) (bound : ℕ) :
    ∃ n : ℕ, bound < n ∧ Even n ∧
      IsLeast {a : ℕ | ∃ b : ℕ, IsIsolated a ∧ IsIsolated b ∧ a + b = n} p := by
  have hp5 : 5 ≤ p := by
    by_contra! h
    interval_cases p <;> norm_num [IsIsolated] at hp
  let m := (p - 1).factorial
  have : NeZero m := ⟨(Nat.factorial_pos _).ne'⟩
  have hcop : p.Coprime m := by
    apply hp.1.coprime_iff_not_dvd.mpr
    intro h
    have h' : p ≤ p - 1 := (hp.1.dvd_factorial).mp h
    omega
  have hu : IsUnit (-(p : ZMod m)) := ((ZMod.isUnit_iff_coprime p m).mpr hcop).neg
  obtain ⟨q, hbig, hq, hcong⟩ := Nat.forall_exists_prime_gt_and_eq_mod hu (max bound (p+4))
  have hbq : bound < q := lt_of_le_of_lt (le_max_left _ _) hbig
  have hpq : p+4 < q := lt_of_le_of_lt (le_max_right _ _) hbig
  have hzero : ((p + q : ℕ) : ZMod m) = ((0 : ℕ) : ZMod m) := by
    push_cast
    rw [hcong]
    simp
  have hmn : m ∣ p + q := Nat.modEq_zero_iff_dvd.mp
    ((ZMod.natCast_eq_natCast_iff (p+q) 0 m).mp hzero)
  have hmultiple {d : ℕ} (hd : 0 < d) (hsmall : d < p) : d ∣ p + q :=
    (Nat.dvd_factorial hd (by omega : d ≤ p - 1)).trans hmn
  let lo := (p - 2).minFac
  let hi := (p + 2).minFac
  have hlo : 2 ≤ lo := (Nat.minFac_prime (by omega : p-2 ≠ 1)).two_le
  have hhi : 2 ≤ hi := (Nat.minFac_prime (by omega : p+2 ≠ 1)).two_le
  have hlop : lo < p := by
    have h : lo ≤ p - 2 := Nat.minFac_le (by omega)
    omega
  have hhip : hi < p := by
    have hsq : hi ^ 2 ≤ p + 2 := Nat.minFac_sq_le_self (by omega) hp.2.2
    have htwice : 2 * hi ≤ hi ^ 2 := by simpa [sq] using Nat.mul_le_mul_right hi hhi
    omega
  have hloadd : lo ∣ q + 2 := by
    have h := Nat.dvd_sub (hmultiple (by omega) hlop) (Nat.minFac_dvd (p-2))
    rwa [show p+q-(p-2)=q+2 by omega] at h
  have hisub : hi ∣ q - 2 := by
    have h := Nat.dvd_sub (hmultiple (by omega) hhip) (Nat.minFac_dvd (p+2))
    rwa [show p+q-(p+2)=q-2 by omega] at h
  have hqiso : IsIsolated q := ⟨hq, composite_of_factor (by omega) (by omega) hisub,
    composite_of_factor (by omega) (by omega) hloadd⟩
  refine ⟨p + q, by omega, even_iff_two_dvd.mpr (hmultiple (by decide) (by omega)), ?_⟩
  refine ⟨⟨q, hp, hqiso, rfl⟩, ?_⟩
  intro a ha
  obtain ⟨b, ha, hb, hab⟩ := ha
  by_contra! hsmall
  have ha2 := ha.1.two_le
  have h : a ∣ a + b := hab ▸ hmultiple (by omega) hsmall
  have hd : a ∣ b := (Nat.dvd_add_iff_right (dvd_refl a)).mpr h
  exact composite_of_factor (by omega) (by omega) hd hb.1

/-- The realized least summands on arbitrarily large even totals have an exact classification. -/
theorem recurring_minima_iff (p : ℕ) :
    (∀ bound : ℕ, ∃ n : ℕ, bound < n ∧ Even n ∧
      IsLeast {a : ℕ | ∃ b : ℕ, IsIsolated a ∧ IsIsolated b ∧ a + b = n} p) ↔
    IsIsolated p ∧ 2 < p := by
  constructor
  · intro h
    obtain ⟨n, hn, hen, hleast⟩ := h 4
    obtain ⟨q, hp, hq, hsum⟩ := hleast.1
    refine ⟨hp, ?_⟩
    have hpge := hp.1.two_le
    obtain ⟨k, hk⟩ := hen
    rcases hq.1.eq_two_or_odd with he | ho <;> omega
  · rintro ⟨hp, hgt⟩ bound
    exact least_summand_recurs hp hgt bound


/-- Both the even total and its least available isolated prime can be arbitrarily large. -/
theorem least_summands_unbounded (cutoff floor : ℕ) :
    ∃ p n : ℕ, cutoff < p ∧ floor < n ∧ Even n ∧
      IsLeast {a : ℕ | ∃ b : ℕ, IsIsolated a ∧ IsIsolated b ∧ a + b = n} p := by
  have hu : IsUnit ((23 : ℕ) : ZMod 30) := (ZMod.isUnit_iff_coprime 23 30).mpr (by decide)
  obtain ⟨p, hbig, hp, hres⟩ := Nat.forall_exists_prime_gt_and_eq_mod hu (max cutoff 7)
  have hc : cutoff < p := lt_of_le_of_lt (le_max_left _ _) hbig
  have h7 : 7 < p := lt_of_le_of_lt (le_max_right _ _) hbig
  have hm : p % 30 = 23 := by
    simpa [Nat.ModEq] using (ZMod.natCast_eq_natCast_iff p 23 30).mp hres
  have h3 : 3 ∣ p - 2 := by omega
  have h5 : 5 ∣ p + 2 := by omega
  have hiso : IsIsolated p := ⟨hp, composite_of_factor (by decide) (by omega) h3,
    composite_of_factor (by decide) (by omega) h5⟩
  obtain ⟨n, hn, he, hmin⟩ := least_summand_recurs hiso (by omega) floor
  exact ⟨p, n, hc, hn, he, hmin⟩

end A398551
