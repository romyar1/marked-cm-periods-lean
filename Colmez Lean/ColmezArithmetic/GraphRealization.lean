import ColmezArithmetic.GraphNeron
import ColmezArithmetic.GraphOver

/-!
# Integral realization of a prescribed complex homomorphism

The statement uses a fixed embedding of the new field. Both equations
are on the original schemes and survive further base change.
-/
noncomputable section
open New New.Arakelov New.ModelDescent CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open CommRingCat NumberField
namespace Colmez.Graph
variable {L K : Type} [Field L] [NumberField L] [Field K] [NumberField K]
    {A B : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [IsAbelianScheme B]
    {X Y : Over (Spec (of ℂ))} [IsAbelianScheme X]
    {i : L →+* ℂ} (p : (Over.map (complexBase i)).obj X ⟶ A)
    (q : (Over.map (complexBase i)).obj Y ⟶ B)
    (f : X ⟶ Y) (φ : L →+* K) (σ : K →+* ℂ)

def Realizes : Prop :=
  ∃ (h : integralOver φ A ⟶ integralOver φ B)
    (a : (Over.map (complexBase σ)).obj X ⟶ integralOver φ A), IsAdditive h ∧
    a.left ≫ pullback.fst A.hom (intBaseHom φ) = p.left ∧
    a.left ≫ h.left ≫ pullback.fst B.hom (intBaseHom φ) = f.left ≫ q.left

set_option maxHeartbeats 1600000 in
theorem realize_generic (hi : σ.comp φ = i)
    (r : (Over.map (specMap i)).obj X ⟶ generic A)
    (t : (Over.map (specMap i)).obj Y ⟶ generic B)
    (hr : @IsGroupBaseChange _ _ (specMap i) (generic A) _ ℤ _ New.instModuleObjInt
      X _ New.instModuleObjInt r)
    (hp : r.left ≫ pullback.fst A.hom (genericBase L) = p.left)
    (hq : t.left ≫ pullback.fst B.hom (genericBase L) = q.left)
    (g : genericOver φ A ⟶ genericOver φ B) [IsAdditive g]
    (hg : ∀ a : (Over.map (specMap σ)).obj X ⟶ genericOver φ A,
      a.left ≫ pullback.fst (generic A).hom (specMap φ) = r.left →
      (a ≫ g).left ≫ pullback.fst (generic B).hom (specMap φ) = f.left ≫ t.left) :
    Realizes p q f φ σ := by
  obtain ⟨a,_,ha⟩ := @factor_linear_base_change _ _ _ (specMap σ) (specMap φ) _
    (spMap_comp_eq hi) ℤ _ (generic A) _ New.instModuleObjInt X _ New.instModuleObjInt r hr
  obtain ⟨v,h,hh,_,hv,hw⟩ := extend_hom φ A B g
  have hc : specMap σ ≫ genericBase K = complexBase σ := spMap_comp_eq rfl
  let u : (Over.map (complexBase σ)).obj X ⟶ integralOver φ A :=
    Over.homMk (a.left ≫ v.left) (by
      rw [Category.assoc,Over.w v]
      change a.left ≫ (genericOver φ A).hom ≫ genericBase K = X.hom ≫ complexBase σ
      rw [← Category.assoc,Over.w a]
      change (X.hom ≫ specMap σ) ≫ genericBase K = _
      rw [Category.assoc,hc])
  refine ⟨h,u,hh,?_,?_⟩
  · change (a.left ≫ v.left) ≫ _ = _
    rw [Category.assoc,hv,← Category.assoc,ha,hp]
  · have hga : (a.left ≫ g.left) ≫ pullback.fst (generic B).hom (specMap φ) =
        f.left ≫ t.left := hg a ha
    change (a.left ≫ v.left) ≫ _ = _
    rw [Category.assoc,hw,← Category.assoc,← Category.assoc,hga,Category.assoc,hq]

end Colmez.Graph
