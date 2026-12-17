import ColmezArithmetic.RankPeriod
import Lib.Adelic.AutomorphicForms.RealConvolution

/-!
# Pulling automorphic test functions across a change of coordinates

Only the real convolution and the finite level are used. The Haar
volumes of the two global quotients need not agree.
-/

noncomputable section
open New New.Space NumberField MeasureTheory Measure
open scoped Classical

namespace Colmez.RankChain
variable {E ι ι' : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] {ε : ι → ℤˣ} {ε' : ι' → ℤˣ}
    {V : Space E ι ε} {V' : Space E ι' ε'}
    {a : GInf E ε → ℂ} {a' : GInf E ε' → ℂ}
    {J : Subgroup (Gf E ι)} {J' : Subgroup (Gf E ι')}

structure TestChange (V : Space E ι ε) (V' : Space E ι' ε')
    (a : GInf E ε → ℂ) (a' : GInf E ε' → ℂ)
    (J : Subgroup (Gf E ι)) (J' : Subgroup (Gf E ι')) where
  map : G E ε →* G E ε'
  cont : Continuous map
  rational : ∀ γ ∈ V.Γ, map γ ∈ V'.Γ
  level : ∀ u ∈ J, ∃ v ∈ J', map (1,u) = (1,v)
  arch : GInf E ε ≃ᵐ GInf E ε'
  real : ∀ x, map (x,1) = (arch x,1)
  haar : MeasurePreserving arch
  kernel : ∀ x, a' (arch x) = a x

namespace TestChange
variable (D : TestChange V V' a a' J J') (w : levelSpace (V'.formRep a') J')

theorem hasLevel : HasLevel (w.val.val ∘ D.map) J := by
  intro u hu g
  obtain ⟨v,hv,he⟩ := D.level u hu
  simp only [Function.comp_apply, map_mul, he]
  exact mem_levelSpace_formRep_iff.mp w.prop v hv _

theorem convolution (ha : Integrable a) :
    realConv a (w.val.val ∘ D.map) = w.val.val ∘ D.map := by
  have ha' : Integrable a' := (D.haar.integrable_comp_emb D.arch.measurableEmbedding).mp
    (by simpa only [Function.comp_def, D.kernel] using ha)
  funext g
  refine Eq.trans ?_ (congrFun (w.val.prop.realConv_eq ha') (D.map g))
  unfold realConv
  rw [← D.haar.integral_comp']
  simp only [D.kernel, Function.comp_apply, map_mul, D.real]

variable [hJ : IsLevel J]

theorem isForm : V.IsForm a (w.val.val ∘ D.map) where
  continuous := w.val.prop.continuous.comp D.cont
  rat_mul γ hγ g := by
    simp only [Function.comp_apply, map_mul]
    exact w.val.prop.rat_mul _ (D.rational γ hγ) _
  exists_level := ⟨⟨J,hJ.isOpen⟩,D.hasLevel w⟩
  bounded := by
    obtain ⟨C,hC⟩ := w.val.prop.bounded
    exact ⟨C,fun g ↦ hC (D.map g)⟩
  realConv_eq := D.convolution w

def pull : levelSpace (V.formRep a) J :=
  ⟨⟨w.val.val ∘ D.map, D.isForm w⟩, mem_levelSpace_formRep_iff.mpr (D.hasLevel w)⟩

theorem pull_apply (g : G E ε) : (D.pull w).val g = w.val (D.map g) := rfl

end TestChange
end Colmez.RankChain
