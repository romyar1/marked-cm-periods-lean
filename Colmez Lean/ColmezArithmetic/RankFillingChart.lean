import ColmezArithmetic.RankFillingBlocks
import ColmezArithmetic.RankColumnFold

/-!
# Coordinates for a principal-level Bessel series

The finite comparison uses a single change of basis, a shift and
compatibility of the two reduction maps. This determines the surviving
rational points for every pair of classes and every residue translate.

The group calculation adapts Axiom Math,
`New/Spanning/Unfolding/PoincareSeries.lean`, lines 743–767, revision
c578e9b1 under Apache 2.0. See `third_party/erh-totally-real`.
-/

noncomputable section
open New New.Space New.Filling NumberField MeasureTheory Measure Subgroup
open scoped Classical

namespace Colmez.RankFilling
open RankChain
variable {E ι : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]
    {ε : ι → ℤˣ} {V : Space E ι ε} {𝔪 : Modulus E} {𝔰 : Shape} {S : Filling E 𝔰}
    {σ : S.ResidueGL →* GL ι 𝔪.ResidueRing}

structure Chart (S : Filling E 𝔰) (V : Space E ι ε) (𝔪 : Modulus E)
    (σ : S.ResidueGL →* GL ι 𝔪.ResidueRing) where
  real : GInf E ε ≃ᵐ (InfinitePlace E → 𝔰.G₁)
  measure : MeasurePreserving real
  rat : S.G E ≃* V.Γ
  finite : Gf E ι ≃* S.GFin
  shift : S.GFin
  real_mul : ∀ (γ : S.G E) (x : GInf E ε),
    real ((rat γ).val.1 * x) = S.ratToInf γ * real x
  finite_rat : ∀ γ : S.G E,
    shift * finite (rat γ).val.2 * shift⁻¹ = S.ratToFin γ
  reduction : ∀ (v : Gf E ι) (s : S.ResidueGL),
    (∃ k : S.latticeStabilizer, S.reduction k = s ∧ k.val = finite v) ↔
    (∃ k : stdLevel E ι, 𝔪.reductionGL k = σ s ∧ k.val = v)

namespace Chart

theorem mem_principalLevel_iff_mem_termsOver {S : Filling E 𝔰} {c : S.Classes} (c' : S.Classes)
    {s : S.ResidueGL} {x : S.GFin} (hx : (S.classRep c)⁻¹ * x ∈ S.principalLevel)
    {k : S.latticeStabilizer} (hk : S.reduction k = s) (γ : S.G E) :
    (S.classRep c')⁻¹ * ((S.ratToFin γ)⁻¹ * (x * (k : S.GFin))) ∈ S.principalLevel ↔
      γ ∈ S.termsOver c s c' := by
  -- With `m = h_c⁻¹ x` in K of reduction 1, the element in question is `(h_c⁻¹ γ_f h_c')⁻¹ m k`.
  obtain ⟨m, hm_red, hm⟩ : ∃ m : S.latticeStabilizer,
      S.reduction m = 1 ∧ (m : S.GFin) = (S.classRep c)⁻¹ * x := mem_map.1 hx
  have h_elem : (S.classRep c')⁻¹ * ((S.ratToFin γ)⁻¹ * (x * (k : S.GFin))) =
      (S.translateByClassReps c c' γ)⁻¹ * (m * k : S.latticeStabilizer) := by
    simp [hm, translateByClassReps, mul_assoc]
  have h_red : S.reduction (m * k) = s := by rw [map_mul, hm_red, hk, one_mul]
  rw [h_elem]
  constructor
  · intro h_mem
    obtain ⟨n, hn_red, hn⟩ : ∃ n : S.latticeStabilizer, S.reduction n = 1 ∧
        (n : S.GFin) = (S.translateByClassReps c c' γ)⁻¹ * (m * k : S.latticeStabilizer) :=
          mem_map.1 h_mem
    have h_term : S.reduction (m * k * n⁻¹) = s := by
      rw [map_mul, map_inv, hn_red, h_red, inv_one, mul_one]
    exact ⟨m * k * n⁻¹, h_term, by simp [hn, mul_assoc]⟩
  · rintro ⟨n, hn_red, hn⟩
    have h_one : S.reduction (n⁻¹ * (m * k)) = 1 := by
      rw [map_mul, map_inv, hn_red, h_red, inv_mul_cancel]
    exact mem_map.2 ⟨n⁻¹ * (m * k), h_one, by simp [hn]⟩

variable (C : Chart S V 𝔪 σ)

def point (c : S.Classes) : Gf E ι := C.finite.symm (C.shift⁻¹ * S.classRep c)

theorem level (v : Gf E ι) :
    C.finite v ∈ S.principalLevel ↔ v ∈ 𝔪.levelOfSubgroup ⊥ := by
  have h := C.reduction v 1
  rw [map_one] at h
  exact h

set_option maxHeartbeats 550000 in
theorem term (c c' : S.Classes) (s : S.ResidueGL) (γ : S.G E) :
    (C.point c')⁻¹ * ((C.rat γ⁻¹).val.2 *
      (C.point c * (New.Rows.liftMod (σ s)).val)) ∈ 𝔪.levelOfSubgroup ⊥ ↔
    γ ∈ S.termsOver c s c' := by
  let k := New.Rows.liftMod (σ s)
  obtain ⟨u,hu,hu'⟩ := (C.reduction k.val s).mpr ⟨k,New.Rows.reductionGL_liftMod _,rfl⟩
  have hfix : (S.classRep c)⁻¹ * S.classRep c ∈ S.principalLevel := by simp
  rw [← C.level, ← mem_principalLevel_iff_mem_termsOver c' hfix hu γ, hu']
  simp only [point, map_mul, map_inv, MulEquiv.apply_symm_apply, Subgroup.coe_inv,
    ← C.finite_rat, mul_inv_rev, inv_inv]
  simp [k, mul_assoc]

end Chart
end Colmez.RankFilling
