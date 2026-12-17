import ColmezArithmetic.SeparationExpansionFramed
import ColmezArithmetic.SeparationExpansionMultiply

/-!
# A single common section over the number field of level one

The actual section at level N is pulled back from level one by
integer multiplication and normalized at zero. All the required
comparison morphisms are constructed before selecting that section.
-/
noncomputable section
open New New.Arakelov New.Space New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum
attribute [local instance] PowerBase.field PowerBase.number PowerBase.abelian PowerBase.integral
  PullbackModel.ring PullbackModel.arc PullbackModel.abelian

namespace IntegralSection.Chart.Framed
variable {E : Type} [Field E] [CMType E] [WeilData E]
    {L : Type} [Field L] [NumberField L] {n : ℕ} {B : HodgeChart L n}
    {H : IntegralSection B.A}
    {σ : L →+* ℂ} {C : H.Chart σ E} {ρ : ℂ ≃+* ℂ} [WeilData (Fibre E ρ)]
    {C' : H.Chart ((ρ : ℂ →+* ℂ).comp σ) (Fibre E ρ)}
    {N : ℕ} {hN : N ≠ 0}
    (Z : C.Framed B ρ C' 1 one_ne_zero) (W : C.Framed B ρ C' N hN)

variable {Z W}

set_option maxHeartbeats 1200000 in
theorem Extension.transition (h : Z.Extension W) :
    ∃ p : W.D.A.left ⟶ Z.D.A.left, p ≫ Z.p.left = W.p.left ∧
      Z.b.IdentitySquare W.b p ∧ Z.b'.IdentitySquare W.b' p := by
  obtain ⟨f,hf,hu,hv⟩ := h
  have hw : W.p.left ≫ B.A.hom = (W.D.A.hom ≫ f) ≫ specMap Z.κ ≫ genericBase L := by
    rw [W.change.isPullback.w,Category.assoc,← Category.assoc f,hf]
  let p := Z.change.isPullback.lift _ _ hw
  have hp : p ≫ Z.p.left = W.p.left := Z.change.isPullback.lift_fst _ _ hw
  have hq : p ≫ Z.D.A.hom = W.D.A.hom ≫ f := Z.change.isPullback.lift_snd _ _ hw
  refine ⟨p,hp,hu.square hq (fun z => ?_),hv.square hq (fun z => ?_)⟩
  · apply Z.change.isPullback.hom_ext
    · rw [Category.assoc,hp,Z.uniform,W.uniform]
    · rw [Category.assoc,hq,← Category.assoc,PowerBase.FibreMap.point_base,
        PowerBase.FibreMap.point_base,hu.fields]
  · apply Z.change.isPullback.hom_ext
    · rw [Category.assoc,hp,Z.uniform',W.uniform']
    · rw [Category.assoc,hq,← Category.assoc,PowerBase.FibreMap.point_base,
        PowerBase.FibreMap.point_base,hv.fields]

theorem multiplied_line {p : W.D.A.left ⟶ Z.D.A.left} (hp : p ≫ Z.p.left = W.p.left) :
    W.D.L.picClass = Z.D.L.picClass.pull ((N • 𝟙 W.D.A).left ≫ p) := by
  have hl : (H.bundle.picClass.pull Z.p.left).pull p = H.bundle.picClass.pull W.p.left := by
    rw [← Pic.pull_comp,hp]
  rw [Pic.pull_comp,Z.power,W.power,pull_nsmul_eq_sq_smul Z.symmetric,map_nsmul,
    hl,map_nsmul,pull_nsmul_eq_sq_smul W.symmetric,
    pull_nsmul_eq_sq_smul W.symmetric,Nat.mul_one,smul_smul,mul_pow]

set_option maxHeartbeats 1800000 in
theorem Extension.reads (h : Z.Extension W) {q : Z.D.Sections} (hq : Z.Reads q) :
    ∃ r, W.Reads r := by
  obtain ⟨p,hp,hu,hv⟩ := h.transition
  obtain ⟨T,hT⟩ := exists_lift_between (X := Z.D.A) (Y := W.D.A) Z.D.L W.D.L _
    (multiplied_line hp)
  obtain ⟨q₀,hn⟩ := Z.b.nonzero_reading 0
  have hn' : Z.Y.read q₀ 0 ≠ 0 := by
    rw [Z.V'.read_zero Z.rigid',Z.fields,RingHom.comp_apply,← Z.V.read_zero Z.rigid]
    exact (map_ne_zero ρ).mpr hn
  let _ : ModuleObj (𝓞 E) W.D.A := W.action
  let _ : ModuleObj (𝓞 (Fibre E ρ)) W.D.A := W.action
  refine ⟨PowerBase.adjustment ((N • 𝟙 W.D.A).left ≫ p) T Z.j W.j q₀ • T q,?_,?_⟩
  · exact Z.V.multiply W.V hu W.act hT Z.lattice W.lattice Z.rigid W.rigid q₀ hn hq.1
  · exact Z.V'.multiply W.V' hv W.act' hT Z.lattice' W.lattice' Z.rigid' W.rigid' q₀ hn' hq.2

end IntegralSection.Chart.Framed
end Colmez.Vacuum
