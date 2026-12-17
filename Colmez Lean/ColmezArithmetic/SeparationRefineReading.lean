import ColmezArithmetic.SeparationRefineCharacteristic
import ColmezArithmetic.SeparationRefineConstant

/-!
# Reading the trace-one comparison in local algebraic frames

The index may be chosen separately at every finite place. Its value at
the complex origin occurs twice on the translated side.
-/
noncomputable section
open New New.Variety New.Arakelov New.WeilData NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum

abbrev Refinement.ratioIndex {I : Type} (i : I) := ((i,(i,i)),((i,i),i))

namespace IntegralSection.Chart
open Refinement
variable {E L : Type} [Field E] [CMType E] [WeilData E] [Field L] [NumberField L]
    {n : ℕ} {B : HodgeChart L n} [ModuleObj (𝓞 E) B.A] {H : IntegralSection B.A}
    {σ : L →+* ℂ} (C : H.Chart σ E) (F : AnalyticFrame (fun z => (C.e z).left) H.bundle)
    (a : 𝓞 E)

set_option maxHeartbeats 1200000 in
theorem ratio_at_zero (i : H.I) (hi : LandsIn (C.e 0).left (H.bundle.opens i)) :
    LandsIn (C.e 0).left ((ratio H.bundle a).opens (ratioIndex i)) := by
  have h₁ : (C.e 0).left ≫ (𝟙 B.A + a • 𝟙 B.A).left = (C.e 0).left := by
    simp only [← Over.comp_left,comp_add,ModuleObj.comp_smul,Category.comp_id,map_zero,smul_zero,
      add_zero]
  have h₂ : (C.e 0).left ≫ (0 : B.A ⟶ B.A).left = (C.e 0).left := by
    simp only [← Over.comp_left,comp_zero,map_zero]
  have h₃ : (C.e 0).left ≫ (a • 𝟙 B.A).left = (C.e 0).left := by
    simp only [← Over.comp_left,ModuleObj.comp_smul,Category.comp_id,map_zero,smul_zero]
  refine landsIn_inf.mpr ⟨landsIn_inf.mpr ⟨landsIn_preimage.mpr ?_,
    landsIn_inf.mpr ⟨landsIn_preimage.mpr ?_,landsIn_preimage.mpr ?_⟩⟩,
    landsIn_inf.mpr ⟨landsIn_inf.mpr ⟨hi,hi⟩,landsIn_preimage.mpr ?_⟩⟩
  · rwa [h₁]
  · rwa [h₂]
  · rwa [h₂]
  · rwa [h₃]

private theorem cancel_reading {x c y g t : ℂ} (hc : c ≠ 0) (hy : y ≠ 0)
    (he : x * (c*c) * y⁻¹ * g = c * (c*c) * (c*c*c)⁻¹ * t) :
    g * x * (c*c) = t*y := by
  rw [← mul_assoc c c c,mul_inv_cancel₀ (mul_ne_zero (mul_ne_zero hc hc) hc),one_mul] at he
  rw [← he]
  field_simp

set_option maxHeartbeats 1850000 in
theorem ratio_reading (hc : C.Covers) (act : C.Equivariant)
    (aut : F.Multiplier (realLattice E Unit) (fockForm _) (signedFactor E))
    (ha : a + star a = 1) (ht : (a : E) = traceOne)
    {u : ((H.I × H.I × H.I) × (H.I × H.I) × H.I) → PointFn B.A.left}
    (hu : (ratio H.bundle a).IsFrame u) (i : H.I)
    (hi : LandsIn (C.e 0).left (H.bundle.opens i)) (z : TorusSpace E)
    (hz : LandsIn (C.e z).left ((ratio H.bundle a).opens (ratioIndex i))) :
    u (ratioIndex i) (of ℂ) (C.e z).left * F.value (z + diagonal a z) i *
        (F.value 0 i * F.value 0 i) =
      u (ratioIndex i) (of ℂ) (C.e 0).left * (F.value z i * F.value z i * F.value (diagonal a z) i) := by
  obtain ⟨G,hG,hval⟩ := C.ratio_frame F a act aut ha ht
  have he := C.frame_constant _ G hc hu hG z 0 _ _ hz (C.ratio_at_zero a i hi)
  have hne := G.nonzero z _ hz
  change G.value z ((i,(i,i)),((i,i),i)) ≠ 0 at hne
  rw [hval] at hne
  have hn := inv_ne_zero (mul_ne_zero_iff.mp hne).2
  rw [inv_inv] at hn
  simp only [ratioIndex,hval,map_zero (diagonal a),zero_add] at he
  exact cancel_reading (F.nonzero 0 _ hi) hn he

end IntegralSection.Chart
end Colmez.Vacuum
