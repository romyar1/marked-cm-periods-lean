import ColmezArithmetic.RankRationalRelabel
import ColmezArithmetic.RankFillingSeries

/-!
# The column sum in the standard Bessel indexing

The finite indicator, the real function and the rational summation
index are all transported by the same frame. This is the pointwise
single-column Poincaré series in the standard coordinates.
-/
noncomputable section
open New New.Space NumberField
open scoped Classical
namespace Colmez.RankFilling
open RankChain RankChain.Relabel

variable {E ι : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]
    {𝔰 : Shape} {S : Filling E 𝔰} {𝔪 : Modulus E} {ε : ι → ℤˣ}

def Frame.standardSeed {σ : 𝔰.BesselIndex → ℤˣ} {W : Space E 𝔰.BesselIndex σ}
    (H : Frame S W (Equiv.refl _)) (p : S.Classes × S.BesselCoord) (z : G E σ) : ℂ :=
  if H.finite.symm ((S.classRep p.1)⁻¹ * H.shift) * z.2 ∈ levelOf (place S) ⊥
  then factor p (H.real z.1) else 0

variable (V : Space E ι ε) (e : ι ≃ 𝔰.BesselIndex)
    (H : Frame S (V.reindex e rfl) (Equiv.refl _)) (hm : IdealMatch S 𝔪)

set_option maxHeartbeats 650000 in
theorem original_seed (p : S.Classes × S.BesselCoord) (z : G E ε) :
    ((originalFrame V e H).chart hm).seed p z = H.standardSeed p (G.reindex e rfl z) := by
  let C := (originalFrame V e H).chart hm
  have hpt : finitePart e (C.point p.1) = H.finite.symm (H.shift⁻¹ * S.classRep p.1) :=
    (finitePart e).apply_symm_apply _
  have hmul : H.finite.symm ((S.classRep p.1)⁻¹ * H.shift) * finitePart e z.2 =
      finitePart e ((C.point p.1)⁻¹ * z.2) := by
    rw [map_mul (finitePart e), map_inv (finitePart e), hpt, ← map_inv H.finite.symm, mul_inv_rev, inv_inv]
  have he : G.reindex e rfl z = (arch e ε z.1,finitePart e z.2) := adelic e z.1 z.2
  change factor p (H.real (arch e ε z.1)) *
    (𝔪.levelOfSubgroup (n := ι) ⊥ : Set (Gf E ι)).indicator 1 ((C.point p.1)⁻¹ * z.2) = _
  rw [Frame.standardSeed, he, principal_eq hm]
  simp only [hmul, principal_iff, Set.indicator, SetLike.mem_coe, Pi.one_apply, mul_ite,
    mul_one, mul_zero]

set_option maxHeartbeats 450000 in
theorem original_sum (p : S.Classes × S.BesselCoord) (z : G E ε) :
    (∑' γ : V.Γ, ((originalFrame V e H).chart hm).seed p (γ.val * z)) =
      ∑' γ : (V.reindex e rfl).Γ, H.standardSeed p (γ.val * G.reindex e rfl z) := by
  rw [← (rationalEquiv e V).toEquiv.tsum_eq]
  refine tsum_congr fun γ ↦ ?_
  rw [original_seed, map_mul]
  rfl

end Colmez.RankFilling
