import ColmezArithmetic.SeesawScalars
import Lib.General.NumberTheory.TotallyRealBase
import Lib.Weil.Unramified.HeckeGL

/-!
# One central generator at each chosen terminal place

The local-generator argument adapts Axiom Math,
`New/UpperBound/Size/ShortColumns.lean`, lines 732–844, revision
c578e9b1, under Apache 2.0. See `third_party/erh-totally-real`.
Here the prime and its chosen factor are arbitrary and the congruence
test is on a specified row in an arbitrary coordinate set.
-/

noncomputable section

open New New.Space NumberField Ideal Valued Matrix
open scoped Classical

namespace Colmez.RankScalar

variable {E : Type} [Field E] [CMType E] {p : ℕ} {z : 𝓞 E} {w : FinPlace E}

def places (p : ℕ) (z : 𝓞 E) := (finPlacesAbove E p).filter fun w ↦ z ∈ w.asIdeal

theorem places_iff (hp : p.Prime) (hz : z * star z = p) :
    w ∈ places p z ↔ z ∈ w.asIdeal := by
  rw [places, Finset.mem_filter, mem_finPlacesAbove_iff hp]
  exact and_iff_right_of_imp fun h ↦ hz ▸ w.asIdeal.mul_mem_right (star z) h

theorem card_places (hp : p.Prime) (hs : SplitsCompletely E p) (hz : z * star z = p) :
    (places p z).card = Fintype.card (InfinitePlace E) := by
  obtain ⟨e⟩ := hs.nonempty_infinitePlace_equiv_finPlace hp
    (a := z) (c := 1) (by simpa using hz) p.coprime_one_right
  let f : ↥(places p z) ≃ {w : FinPlace E // z ∈ w.asIdeal ∧ (p : 𝓞 E) ∈ w.asIdeal} :=
    Equiv.subtypeEquivRight fun _ ↦ by simp [places, mem_finPlacesAbove_iff hp, and_comm]
  exact (Fintype.card_coe _).symm.trans (Fintype.card_congr (f.trans e.symm))

theorem star_away (hp : p.Prime) (hs : SplitsCompletely E p) (hz : z * star z = p)
    (hw : w ∈ places p z) : z ∉ (star w).asIdeal := by
  have hmem := (mem_finPlacesAbove_iff hp).mp (Finset.mem_filter.mp hw).1
  rw [mem_star_place, hs.star_mem_iff_notMem hmem (a := z) (c := 1)
    (by simpa using hz) p.coprime_one_right, not_not]
  exact (places_iff hp hz).mp hw

/-- A unit supported on a single split pair with exact residue order. -/
structure Generator (w : FinPlace E) (p : ℕ) where
  ν : unitary (𝔸f E)
  integral : ν.val ∈ Ô E
  support : ∀ u : FinPlace E, u ≠ w → star u ≠ w → ν.val u = 1
  order : ∀ i : ℕ, v (ν.val w ^ i - 1) < 1 ↔ p-1 ∣ i

theorem exists_generator (hsplit : star w ≠ w) (hq : w.q = p) : Nonempty (Generator w p) := by
  obtain ⟨x, hx⟩ : ∃ x : (LocInt w).unitGroup,
      orderOf ((LocInt w).unitGroupToResidueFieldUnits x) = Nat.card (ResField w)ˣ :=
    (LocInt w).surjective_unitGroupToResidueFieldUnits.exists.1 IsCyclic.exists_ofOrder_eq_natCard
  have hpow (i : ℕ) : v (((x : (LocField w)ˣ) : LocField w) ^ i - 1) < 1 ↔ p-1 ∣ i := by
    rw [← hq, ← card_ResField, ← Nat.card_units, ← hx, orderOf_dvd_iff_pow_eq_one]
    exact ⟨fun h ↦ Units.ext (residue_eq_iff_valuation_sub_lt_one.mpr h),
      fun h ↦ residue_eq_iff_valuation_sub_lt_one.mp (Units.ext_iff.mp h)⟩
  have hu {y : (LocField w)ˣ} (hy : v y.val = 1) (u : FinPlace E) :
      v ((locIdele w y).val u) = 1 :=
    mem_idelesUnitOff.mp (locIdele_mem_idelesUnitOff (S := ∅) hy) u (Set.notMem_empty u)
  refine ⟨divStar (locIdele w x), ?_, fun u h h' ↦ ?_, fun i ↦ ?_⟩
  · simp [coe_divStar, ← map_inv, mem_Ô, hu, (v.mem_unitGroup_iff _ _).mp x.property]
  · simp [coe_divStar, ← map_inv, h, h']
  · simpa [coe_divStar, ← map_inv, hsplit, ← WithZero.exp_add] using hpow i

def generator (hp : p.Prime) (hs : SplitsCompletely E p) (hz : z * star z = p)
    (hw : w ∈ places p z) : Generator w p :=
  Classical.choice (exists_generator
    (fun h ↦ star_away hp hs hz hw (h.symm ▸ (places_iff hp hz).mp hw))
    (hs.q_eq ((mem_finPlacesAbove_iff hp).mp (Finset.mem_filter.mp hw).1)))

variable (n : Type) [Fintype n] [DecidableEq n] (g : Generator w p)

theorem Generator.compact : scalarFin n g.ν ∈ maxCompactAt n w :=
  Seesaw.scaling_mem_compact n g.integral g.support

theorem Generator.principal {aux : 𝓞 E} (ha : aux ∉ w.asIdeal) (ha' : aux ∉ (star w).asIdeal) :
    scalarFin n g.ν ∈ principalLevel n aux :=
  inf_supportedOn_le_principalLevel (S := {w}) (by simpa using And.intro ha ha') (g.compact n)

theorem Generator.scalar_entry (i : ℕ) (u : FinPlace E) :
    ((scalarFin n g.ν ^ i).atPlace u).val - 1 = diagonal fun _ ↦ g.ν.val u ^ i - 1 := by
  rw [← map_pow]
  have he : ((scalarFin n (g.ν ^ i)).atPlace u).val = diagonal fun _ : n ↦ (g.ν ^ i).val u :=
    diagonal_map rfl
  rw [he]
  simp [← diagonal_one, diagonal_sub]

/-- The last-row condition detects the full order of the scalar. -/
theorem Generator.row_order (hp : p.Prime) (hs : SplitsCompletely E p) (hz : z * star z = p)
    (hw : w ∈ places p z) (b : n) (i : ℕ) :
    scalarFin n g.ν ^ i ∈ (congruenceGL (Ô E ∙ algebraMap (𝓞 E) (𝔸f E) z)
      (fun _ : Unit ↦ b)).subgroupOf (U 1) ↔ p-1 ∣ i := by
  have hc := pow_mem (g.compact n).1 i
  have hv (u : FinPlace E) (hu : z ∈ u.asIdeal) : u.intValuation z = WithZero.exp (-1) :=
    hs.intValuation_eq_of_mul_star (hz ▸ u.asIdeal.mul_mem_right (star z) hu)
      (a := z) (c := 1) (by simpa using hz) p.coprime_one_right hu
  have hlt (x : WithZero (Multiplicative ℤ)) : x < 1 ↔ x ≤ .exp (-1) := by
    simp [← WithZero.lt_mul_exp_iff_le, ← WithZero.exp_add]
  rw [← g.order i, hlt]
  constructor
  · intro h
    have h₁ := (sub_one_mem_span_iff_atPlace hc).mp (h.2 () b) w ((places_iff hp hz).mp hw)
    rwa [g.scalar_entry n, diagonal_apply_eq, hv w ((places_iff hp hz).mp hw)] at h₁
  · intro h
    refine ⟨hc, fun _ a ↦ (sub_one_mem_span_iff_atPlace hc).mpr fun u hu ↦ ?_⟩
    rw [g.scalar_entry n, hv u hu]
    by_cases he : u = w
    · subst u
      by_cases ha : b = a
      · subst a
        rwa [diagonal_apply_eq]
      · simp [diagonal_apply_ne _ ha]
    · have hs' : star u ≠ w := fun he' ↦ star_away hp hs hz ((places_iff hp hz).mpr hu)
        (he'.symm ▸ (places_iff hp hz).mp hw)
      simp [g.support u he hs']

end Colmez.RankScalar
