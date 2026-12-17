import ColmezArithmetic.SeparationSeedAnalytic
import ColmezArithmetic.SeparationIntegralUniform

/-!
# Pulling the integral CM action to the chosen marker field

All endomorphisms and the adjoint pairing live on the initial
abelian scheme over the ring of integers. The two coefficient
embeddings use the same action by base change.
-/
noncomputable section
open New New.Arakelov New.Space New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum.IntegralSection.Chart
attribute [local instance] Marker.field Marker.number Marker.Extension.field Marker.Extension.number
variable {E F : Type} [Field E] [CMType E] [WeilData E] [Field F] [CMType F] [WeilData F]
    {L : Type} [Field L] [NumberField L] {n : ℕ} {B : HodgeChart L n}
    {H : IntegralSection B.A} {σ τ : L →+* ℂ} {C : H.Chart σ E}
    {M : C.Marker B} {R : M.Extension} {e : R.k →+* ℂ} (K : H.Chart τ F)

def Equivariant [ModuleObj (𝓞 F) B.A] : Prop :=
  ∀ (a : 𝓞 F) (z : TorusSpace F), K.e (diagonal a z) = a • K.e z

def _root_.Colmez.Vacuum.IntegralSection.Adjoint (E : Type) [Field E] [CMType E]
    (H : IntegralSection B.A) [ModuleObj (𝓞 E) B.A] : Prop :=
  ∀ (a : 𝓞 E) ⦃T : Over (Spec (of (𝓞 L)))⦄ (x y : T ⟶ B.A),
    H.bundle.picClass.pairing (a • x) y = H.bundle.picClass.pairing x (star a • y)

namespace Marker.Extension
variable {K}

theorem Uniform.action_of [ModuleObj (𝓞 F) B.A] (T : R.Uniform e K) (ha : K.Equivariant) :
    T.Action := by
  intro a z
  have cm := isGroupBaseChange_counit (O := 𝓞 F) (A := B.A) R.base
  apply cm.isPullback.hom_ext
  · rw [T.uniform,Category.assoc _ (a • 𝟙 R.A).left,cm.smul_id_comp,
      ← Category.assoc _ R.p.left,T.uniform,← Over.comp_left,ModuleObj.comp_smul,
      Category.comp_id,ha]
  · have hbase (w : TorusSpace F) :
        (atGeneric T.U.expMap w ≫ (R.π e).left) ≫ R.A.hom = specMap e := by
      rw [Category.assoc,(isGroupBaseChange_counit (O := 𝓞 F) (A := R.A) (specMap e)).isPullback.w,← Category.assoc,atGeneric_eq,Over.w]
      exact Category.id_comp _
    rw [hbase,Category.assoc _ (a • 𝟙 R.A).left,Over.w,hbase]

theorem adjoint_of [ModuleObj (𝓞 E) B.A] (h : H.Adjoint E) :
    R.Adjoint := by
  intro a T x y
  exact Change.adjoint (isGroupBaseChange_counit (O := 𝓞 E) (A := B.A) R.base)
    a (star a) (h a) x y

theorem symmetric_of (h : H.bundle.picClass.ParallelogramLaw) :
    R.polarization.ParallelogramLaw :=
  Change.symmetric R.change h

end Marker.Extension
end Colmez.Vacuum.IntegralSection.Chart
