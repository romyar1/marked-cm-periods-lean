import ColmezArithmetic.SeparationExpansionArc
import ColmezArithmetic.SeparationExpansionLevel

/-!
# The level transitions over a fixed polarized chart

Only the coefficient fields and valuation rings need to be matched
across levels. The power lines are multiplication pullbacks of the
same symmetric line. The maps of abelian schemes and the comparison
of Picard classes follow by base change and the parallelogram law.
-/
noncomputable section
open New New.Arakelov New.Space New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum
attribute [local instance] PowerBase.field PowerBase.number PowerBase.abelian PowerBase.integral
  PullbackModel.ring PullbackModel.arc PullbackModel.abelian

namespace IntegralSection.Chart.Level
variable {E : Type} [Field E] [CMType E] [WeilData E]
    {L : Type} [Field L] [NumberField L] {n : ℕ} {B : HodgeChart L n}
    {H : IntegralSection B.A}
    {σ : L →+* ℂ} {C : H.Chart σ E} {ρ : ℂ ≃+* ℂ} [WeilData (Fibre E ρ)]
    {C' : H.Chart ((ρ : ℂ →+* ℂ).comp σ) (Fibre E ρ)}
    {i : InfinitePlace E → Fin n} {s t : InfinitePlace E → ℂ} {N : ℕ} {hN : N ≠ 0}
    (Z : C.Level B ρ C' i s t 1 one_ne_zero) (W : C.Level B ρ C' i s t N hN)

abbrev lineClass : Pic W.D.A.left := H.bundle.picClass.pull W.p.left

structure OverChart : Prop where
  symmetric : W.lineClass.ParallelogramLaw
  power : W.D.L.picClass = W.lineClass.pull ((2 * N) • 𝟙 W.D.A).left
  uniform : ∀ z, W.b.point z ≫ W.p.left = (C.e z).left
  uniform' : ∀ z, W.b'.point z ≫ W.p.left = (C'.e z).left

def Extension : Prop :=
  ∃ f : Spec (of W.D.k) ⟶ Spec (of Z.D.k),
    f ≫ specMap Z.κ = specMap W.κ ∧ Z.b.Extends W.b f ∧ Z.b'.Extends W.b' f

variable {Z W}

set_option maxHeartbeats 1200000 in
theorem Extension.transition (h : Z.Extension W) (hZ : Z.OverChart) (hW : W.OverChart) :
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
    · rw [Category.assoc,hp,hZ.uniform,hW.uniform]
    · rw [Category.assoc,hq,← Category.assoc,PowerBase.FibreMap.point_base,
        PowerBase.FibreMap.point_base,hu.fields]
  · apply Z.change.isPullback.hom_ext
    · rw [Category.assoc,hp,hZ.uniform',hW.uniform']
    · rw [Category.assoc,hq,← Category.assoc,PowerBase.FibreMap.point_base,
        PowerBase.FibreMap.point_base,hv.fields]

theorem OverChart.base_line (hZ : Z.OverChart) (hW : W.OverChart)
    {p : W.D.A.left ⟶ Z.D.A.left} (hp : p ≫ Z.p.left = W.p.left) :
    Z.D.L.picClass.pull p = W.lineClass.pull ((2 : ℕ) • 𝟙 W.D.A).left := by
  rw [hZ.power,pull_nsmul_eq_sq_smul hZ.symmetric,map_nsmul,Nat.mul_one,
    pull_nsmul_eq_sq_smul hW.symmetric,lineClass,lineClass,← Pic.pull_comp,hp]

set_option maxHeartbeats 1000000 in
theorem Extension.link (h : Z.Extension W) (hZ : Z.OverChart) (hW : W.OverChart) :
    Nonempty (Z.tangentAt.Link W.tangentAt) := by
  obtain ⟨p,hp,hu,hv⟩ := h.transition hZ hW
  refine ⟨⟨p,?_,hu,hv⟩⟩
  change W.D.L.picClass = N^2 • Z.D.L.picClass.pull p
  rw [hZ.base_line hW hp,hW.power,pull_nsmul_eq_sq_smul hW.symmetric,
    pull_nsmul_eq_sq_smul hW.symmetric,smul_smul,mul_pow,Nat.mul_comm (N^2)]

end IntegralSection.Chart.Level
end Colmez.Vacuum
