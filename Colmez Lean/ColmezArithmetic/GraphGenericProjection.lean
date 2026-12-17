import ColmezArithmetic.GraphIntegral
import ColmezArithmetic.GraphFibre

/-!
# The generic projection and its conjugates

A class pulled from the generic fibre gives the same class on the
conjugate complex fibre for every extension of the field embedding.
-/
noncomputable section
open New New.Arakelov New.Variety New.ModelDescent CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits CommRingCat NumberField
namespace Colmez.Graph
open Vacuum.Refinement
variable {L : Type} [Field L] [NumberField L] (σ : L →+* ℂ)
    (A : Over (Spec (of (𝓞 L)))) [IsAbelianScheme A]

private theorem exists_projection :
    ∃ r : (Over.map (specMap σ)).obj (fibre σ A) ⟶ generic A,
      IsGroupBaseChange (R := ℤ) (specMap σ) r ∧
      r.left ≫ pullback.fst A.hom (genericBase L) = (projection σ A).left :=
  factor_linear_base_change _ _ (show specMap σ ≫ genericBase L = complexBase σ from
    spMap_comp_eq rfl) (isGroupBaseChange_counit (O := ℤ) (A := A) (complexBase σ))

def genericProjection : (Over.map (specMap σ)).obj (fibre σ A) ⟶ generic A :=
  (exists_projection σ A).choose

theorem genericProjection_base :
    IsGroupBaseChange (R := ℤ) (specMap σ) (genericProjection σ A) :=
  (exists_projection σ A).choose_spec.1

theorem genericProjection_fst :
    (genericProjection σ A).left ≫ pullback.fst A.hom (genericBase L) = (projection σ A).left :=
  (exists_projection σ A).choose_spec.2

variable {σ A} {σ₀ : L →+* ℂ} {s : ℂ ≃+* ℂ}
    {j : (Over.map (specMap s.toRingHom)).obj (fibre σ A) ⟶ fibre σ₀ A}

theorem genericProjection_conjugate (hs : ∀ x, s (σ₀ x) = σ x)
    (hj : j.left ≫ (projection σ₀ A).left = (projection σ A).left) :
    j.left ≫ (genericProjection σ₀ A).left = (genericProjection σ A).left := by
  apply pullback.hom_ext
  · rw [Category.assoc,genericProjection_fst,hj,genericProjection_fst]
  · change (j.left ≫ (genericProjection σ₀ A).left) ≫ (generic A).hom =
      (genericProjection σ A).left ≫ (generic A).hom
    rw [Category.assoc,Over.w,Over.w]
    change j.left ≫ (fibre σ₀ A).hom ≫ specMap σ₀ = (fibre σ A).hom ≫ specMap σ
    have he : specMap s.toRingHom ≫ specMap σ₀ = specMap σ :=
      spMap_comp_eq (show s.toRingHom.comp σ₀ = σ from RingHom.ext hs)
    rw [← Category.assoc,Over.w j]
    exact (Category.assoc _ _ _).trans (congrArg ((fibre σ A).hom ≫ ·) he)

theorem genericClass_conjugate {J : Type} {N : LineBundle (fibre σ₀ A).left J}
    {c : Pic (generic A).left} (hc : N.picClass = c.pull (genericProjection σ₀ A).left)
    (hs : ∀ x, s (σ₀ x) = σ x)
    (hj : j.left ≫ (projection σ₀ A).left = (projection σ A).left) :
    (N.pull j.left).picClass = c.pull (genericProjection σ A).left := by
  change N.picClass.pull j.left = _
  rw [hc,← Pic.pull_comp,genericProjection_conjugate hs hj]

end Colmez.Graph
