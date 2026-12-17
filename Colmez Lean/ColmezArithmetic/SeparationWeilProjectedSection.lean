import ColmezArithmetic.SeparationWeilSignedMark
import ColmezArithmetic.SeparationWeilInvertible
import ColmezArithmetic.BostBaseChange

/-!
# Sections before choosing an integral chart at zero

For the original line the signed frame on the marked geometric
fibre gives both a nonzero integral section and a finite invertible
module of all sections. Neither step uses an integral basis or an
integral chart containing the zero section.
-/
noncomputable section
open New New.Arakelov New.Space New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez
open Vacuum Vacuum.IntegralSection Vacuum.Poincare Vacuum.Refinement
variable {E L : Type} [Field E] [CMType E] [WeilData E] [Field L] [NumberField L]
    {n : ℕ} {B : HodgeChart L n} {σ : L →+* ℂ}
    [ModuleObj (𝓞 E) B.A] {d : Fin n → E →ₐ[ℚ] L} {Λ : Submodule ℤ (Fin n → ℂ)}
    {Q : Over (Spec (of ℂ))} [IsAbelianScheme Q] [ModuleObj (𝓞 E) Q]
    {p : (Over.map (complexBase σ)).obj Q ⟶ B.A}
    {J : Type} {M : LineBundle B.A.left J}
    {J' : Type} {N : LineBundle Q.left J'}
    {v : Uniformisation Q (TorusSpace E)}
    (U : CMExponential B.A d σ Λ) {I : Type}
    (e : InfinitePlace E ≃ I) (i : I ≃ Fin n) {s : I → ℂ} (hs : ∀ j, s j ≠ 0)

local notation "f" => axisMap B U e i hs

set_option maxHeartbeats 2700000 in
theorem SignedLine.integral_space (S : SignedLine v N)
    (hp : IsGroupBaseChange (R := 𝓞 E) _ p)
    (lat : v.lattice = realLattice E Unit)
    (cls : (M.pull p.left).picClass = N.picClass)
    (proj : ∀ z, atGeneric (O := ℂ) v.expMap z ≫ p.left = (f z).left)
    {r : J → PointFn (Spec (of (𝓞 L)))}
    (hr : (M.pull (0 : Over.mk (𝟙 (Spec (of (𝓞 L)))) ⟶ B.A).left).IsFrame r)
    (hq : CMExponential.Projective Q) :
    Nontrivial (M.H0 (𝓞 L)) ∧ Module.Invertible (𝓞 L) (M.H0 (𝓞 L)) := by
  obtain ⟨F,_,_,aut,_⟩ := S.reading
  obtain ⟨G,hG⟩ := signed_of_class lat F aut _ proj cls
  have hem (z : TorusSpace E) : (liftBase σ).hom ≫ hp.pointEquiv (v.expMap z) = f z := by
    apply Over.OverMorphism.ext
    change 𝟙 _ ≫ (v.expMap z).left ≫ p.left = _
    rw [Category.id_comp]
    simpa only [atGeneric_eq] using proj z
  have per (z : TorusSpace E) : Axis.linear e i (B.regular σ) hs z ∈ Λ ↔
      z ∈ realLattice E Unit := by
    rw [← U.ker,← lat,v.eq_zero_iff]
    change f z = 0 ↔ _
    rw [← hem,← cancel_epi (liftBase σ).inv,← Category.assoc,
      Iso.inv_hom_id,Category.id_comp,comp_zero,map_eq_zero_iff _ hp.pointEquiv.injective]
  let H := SectionLine.trivial U
  let X := bareChart U e i hs H per
  have par : M.picClass.ParallelogramLaw := by
    apply Change.symmetric_of_marked (complexMap_injective σ) hp
    rw [Pic.pull_picClass,cls]
    exact S.parallelogram
  obtain ⟨_,_,_,emb,aux⟩ := projective_of_groupBaseChange hp hq
  have hc : X.Covers := bare_covers U e i hs H per
  obtain ⟨t,ht⟩ := X.integral_section G hc hG par emb aux
  exact ⟨⟨⟨t,0,ht⟩⟩,X.invertible_along G hc hG par hr emb aux⟩

end Colmez
