import ColmezArithmetic.SeparationWeilAlong

/-!
# Recovering the characteristic independently of global sections

The trace-one graph and the Gaussian metric determine the signed
multiplier of the line itself, on any torus chart.
-/
noncomputable section
open New New.Variety New.Arakelov New.WeilData NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum.IntegralSection.Chart
open Refinement
variable {E L : Type} [Field E] [CMType E] [WeilData E] [Field L] [NumberField L]
    {n : ℕ} {B : HodgeChart L n} [ModuleObj (𝓞 E) B.A] {H : IntegralSection B.A}
    {σ : L →+* ℂ} {J : Type} {M : LineBundle B.A.left J}
    (C : H.Chart σ E) (F : AnalyticFrame (fun z => (C.e z).left) M)
    (a : 𝓞 E)

theorem ratio_zero_along (i : J) (hi : LandsIn (C.e 0).left (M.opens i)) :
    LandsIn (C.e 0).left ((ratio M a).opens (ratioIndex i)) := by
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

set_option maxHeartbeats 1250000 in
theorem metric_graph_along (act : C.Equivariant) (metric : F.Metric (realLattice E Unit) (fockForm _))
    (ha : a + star a = 1) (ht : (a : E) = traceOne) :
    ∃ G : AnalyticFrame (fun z => (C.e z).left) (ratio M a),
      (∀ l ∈ realLattice E Unit, ∀ z i, LandsIn (C.e z).left ((ratio M a).opens i) →
        ‖G.value (z+l) i‖ = ‖G.value z i‖) ∧
        ∀ (z : TorusSpace E) (i : J), G.value z (ratioIndex i) = F.value (z + diagonal a z) i *
          (F.value 0 i * F.value 0 i) * (F.value z i * F.value z i * F.value (diagonal a z) i)⁻¹ := by
  have hF : F.NormLaw (realLattice E Unit) factor := by
    intro l hl z i hi
    rw [metric _ hl _ _ hi,factor,norm_mul,signed_appell.norm_eq_one _ hl,one_mul]
  let f := a • 𝟙 B.A
  refine F.metric_quotient f.left (diagonal a) (𝟙 B.A + f).left
    (0 : B.A ⟶ B.A).left ?_ ?_ ?_ (fun _ hl => diagonal_lattice a hl)
    hF (fun _ hl z => factor_trace a ha ht hl z) (fun _ hl z => factor_ne hl z)
  · intro z
    simp only [f,← Over.comp_left,ModuleObj.comp_smul,Category.comp_id,act a]
  · intro z
    simp only [f,← Over.comp_left,comp_add,ModuleObj.comp_smul,Category.comp_id,map_add,act a]
  · intro z
    simp only [← Over.comp_left,comp_zero,map_zero]

set_option maxHeartbeats 1600000 in
theorem signed_of_metric_along (hc : C.Covers) (act : C.Equivariant)
    (metric : F.Metric (realLattice E Unit) (fockForm _))
    (ha : a + star a = 1) (ht : (a : E) = traceOne)
    (hg : (ratio M a).picClass = 0) :
    F.Multiplier (realLattice E Unit) (fockForm _) (signedFactor E) := by
  obtain ⟨G,hG,hval⟩ := C.metric_graph_along F a act metric ha ht
  obtain ⟨u,hu⟩ := LineBundle.exists_isFrame_of_picClass_eq_zero hg
  have per (l : TorusSpace E) (hl : l ∈ realLattice E Unit) (z : TorusSpace E) :
      (C.e (z+l)).left = (C.e z).left := by rw [map_add,(C.kernel _).mpr hl,add_zero]
  have hper := G.trivial_periods hc.1 per hu hG
  obtain ⟨j,hj⟩ := M.exists_landsIn (C.e 0).left
  intro l hl z i hi
  have inside (w : TorusSpace E) (hw : w ∈ realLattice E Unit) :
      LandsIn (C.e w).left (M.opens j) := by
    rw [(C.kernel _).mpr hw,← map_zero C.e]
    exact hj
  have eq := hper l hl 0 _ (C.ratio_zero_along a j hj)
  rw [zero_add,one_mul,hval,hval,map_zero,zero_add] at eq
  have h₁ := F.shift_of_metric hc.1 metric hl (per _ hl) (diagonal a l) j j
    (inside _ (diagonal_lattice a hl)) hj
  rw [add_comm (diagonal a l) l] at h₁
  have h₂ := lattice_sign a (F.nonzero _ _ (inside l hl))
    (F.nonzero _ _ (inside _ (diagonal_lattice a hl))) (F.nonzero _ _ hj) eq ha ht l h₁
  have h₃ := F.shift_of_metric hc.1 metric hl (per _ hl) z i j hi hj
  apply mul_right_cancel₀ (F.nonzero _ _ hj)
  rw [h₃,h₂,Complex.exp_add]
  ring

end Colmez.Vacuum.IntegralSection.Chart
