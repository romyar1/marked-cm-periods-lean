import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Data.Set.Card

/-!
# The compact cut has covering multiplicity one

For `J ≤ A ≤ H`, the cut is the image of `A/J` in `H/J`. This calculation
does not assume that either level is normal. It is used with the ambient
finite adelic group, its integral compact `A`, and a Bessel subgroup `S`.
-/

noncomputable section

open QuotientGroup

namespace Colmez.Seesaw

variable {H : Type*} [Group H] {J A S : Subgroup H} {Ω : Finset (H ⧸ J)}

/-- A finite cut exists whenever the level has finite index in the compact.
The index of the compact in the ambient group can be infinite. -/
theorem exists_compact_cut (hJ : J ≤ A) [Finite (A ⧸ J.subgroupOf A)] :
    ∃ Ω : Finset (H ⧸ J), ∀ h : H, (h : H ⧸ J) ∈ Ω ↔ h ∈ A := by
  classical
  let image : A ⧸ J.subgroupOf A → H ⧸ J := fun q ↦ ↑(q.out : H)
  let Ω := (Set.finite_range image).toFinset
  refine ⟨Ω, fun h ↦ ?_⟩
  rw [show Ω = (Set.finite_range image).toFinset from rfl, Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨q, hq⟩
    have hh : (q.out : H)⁻¹ * h ∈ J := QuotientGroup.eq.mp hq
    simpa using A.mul_mem q.out.property (hJ hh)
  · intro hh
    let a : A := ⟨h, hh⟩
    let q : A ⧸ J.subgroupOf A := ↑a
    refine ⟨q, ?_⟩
    have he : (q.out : A)⁻¹ * a ∈ J.subgroupOf A :=
      QuotientGroup.eq.mp (show (q.out : A ⧸ J.subgroupOf A) = ↑a from q.out_eq')
    exact QuotientGroup.eq.mpr (show (q.out : H)⁻¹ * h ∈ J from he)

/-- The finite Bessel elements in the compact permute its cosets. -/
theorem compact_cut_stable (hΩ : ∀ h : H, (h : H ⧸ J) ∈ Ω ↔ h ∈ A)
    (p : S) (hp : (p : H) ∈ A) (t : H ⧸ J) : t ∈ Ω ↔ p • t ∈ Ω := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective t
  change (x : H ⧸ J) ∈ Ω ↔ (↑((p : H) * x) : H ⧸ J) ∈ Ω
  rw [hΩ, hΩ]
  exact ⟨A.mul_mem hp, fun h ↦ by simpa using A.mul_mem (A.inv_mem hp) h⟩

/-- The set of covering classes is a singleton on the cut. This explicit
form is compatible with the definition of `New.Seesaw.coverMultiplicity`. -/
theorem compact_cut_singleton (S : Subgroup H)
    (hΩ : ∀ h : H, (h : H ⧸ J) ∈ Ω ↔ h ∈ A) {t : H ⧸ J} (ht : t ∈ Ω) :
    QuotientGroup.mk (s := A.subgroupOf S) '' {r : S | r⁻¹ • t ∈ Ω} =
      {(↑(1 : S) : S ⧸ A.subgroupOf S)} := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective t
  have hx := (hΩ x).mp ht
  ext q
  constructor
  · rintro ⟨r, hr, rfl⟩
    have h : (r : H)⁻¹ * x ∈ A := (hΩ _).mp hr
    apply Set.mem_singleton_iff.mpr
    apply QuotientGroup.eq.mpr
    change (r : H)⁻¹ * 1 ∈ A
    simpa using A.mul_mem h (A.inv_mem hx)
  · rintro rfl
    exact ⟨1, by simpa using ht, rfl⟩

theorem compact_cut_multiplicity (S : Subgroup H)
    (hΩ : ∀ h : H, (h : H ⧸ J) ∈ Ω ↔ h ∈ A) {t : H ⧸ J} (ht : t ∈ Ω) :
    (QuotientGroup.mk (s := A.subgroupOf S) '' {r : S | r⁻¹ • t ∈ Ω}).ncard = 1 := by
  rw [compact_cut_singleton S hΩ ht, Set.ncard_singleton]

/-- The compact cut has exactly the relative index of the level inside
the compact. In particular a level-index bound is the cardinality input
for the tensor coefficient estimate. -/
theorem compact_cut_card (hΩ : ∀ h : H, (h : H ⧸ J) ∈ Ω ↔ h ∈ A) :
    Ω.card = J.relIndex A := by
  let f : A ⧸ J.subgroupOf A → Ω := fun q ↦
    ⟨↑(q.out : H), (hΩ _).mpr q.out.property⟩
  have hi : Function.Injective f := by
    intro q q' h
    have he : (↑(q.out : H) : H ⧸ J) = ↑(q'.out : H) := congrArg Subtype.val h
    have hh : q.out⁻¹ * q'.out ∈ J.subgroupOf A :=
      (show (q.out : H)⁻¹ * (q'.out : H) ∈ J from QuotientGroup.eq.mp he)
    exact q.out_eq'.symm.trans ((QuotientGroup.eq.mpr hh).trans q'.out_eq')
  have hs : Function.Surjective f := by
    rintro ⟨t, ht⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective t
    let a : A := ⟨x, (hΩ _).mp ht⟩
    let q : A ⧸ J.subgroupOf A := ↑a
    have hh : q.out⁻¹ * a ∈ J.subgroupOf A :=
      QuotientGroup.eq.mp (show (q.out : A ⧸ J.subgroupOf A) = ↑a from q.out_eq')
    exact ⟨q, Subtype.ext (QuotientGroup.eq.mpr (show (q.out : H)⁻¹ * x ∈ J from hh))⟩
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hi, hs⟩)).symm

end Colmez.Seesaw
