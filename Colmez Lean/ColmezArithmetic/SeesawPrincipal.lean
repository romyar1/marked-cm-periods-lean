import ColmezArithmetic.RankPrincipalAction
import ColmezArithmetic.SeesawChoices

/-!
# Principal cosets at the standard compact equal residue matrices

Reduction identifies the summation set with the full finite general
linear group. Its inverse is given by any fixed integral lift.
-/
noncomputable section
open New New.Space NumberField Matrix
open scoped Classical
namespace Colmez.Seesaw

variable {E ι : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]
    (𝔪 : Modulus E) (Ω : Finset (Gf E ι ⧸ 𝔪.levelOfSubgroup ⊥))
    (hΩ : ∀ g : Gf E ι, (g : Gf E ι ⧸ 𝔪.levelOfSubgroup ⊥) ∈ Ω ↔ g ∈ stdLevel E ι)

theorem principal_iff (u v : stdLevel E ι) :
    (u.val : Gf E ι ⧸ 𝔪.levelOfSubgroup ⊥) = v.val ↔ 𝔪.reductionGL u = 𝔪.reductionGL v := by
  rw [QuotientGroup.eq]
  constructor
  · rintro ⟨w,hw,he⟩
    have h : w = u⁻¹ * v := Subtype.ext he
    change 𝔪.reductionGL w = 1 at hw
    simpa [h,inv_mul_eq_one] using hw
  · intro he
    exact ⟨u⁻¹*v, show 𝔪.reductionGL (u⁻¹*v) = 1 by simp [he], rfl⟩

def principalEquiv : GL ι 𝔪.ResidueRing ≃ ↥Ω :=
  Equiv.ofBijective (fun g ↦ ⟨↑(New.Rows.liftMod g).val, (hΩ _).mpr (New.Rows.liftMod g).2⟩) (by
    constructor
    · intro g g' h
      have he := (principal_iff 𝔪 (New.Rows.liftMod g) (New.Rows.liftMod g')).mp (congrArg Subtype.val h)
      simpa using he
    · rintro ⟨q,hq⟩
      obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective q
      let k : stdLevel E ι := ⟨x,(hΩ x).mp hq⟩
      exact ⟨𝔪.reductionGL k,Subtype.ext ((principal_iff 𝔪 _ k).mpr (New.Rows.reductionGL_liftMod _))⟩)

end Colmez.Seesaw
