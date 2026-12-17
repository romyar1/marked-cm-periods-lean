import ColmezArithmetic.GraphGenericProjection
import ColmezArithmetic.CanonicalProjective
import New.Derivatives.Vacuum.MarkedGenericFibre

/-!
# A projective system with rational Picard class

Choose a symmetric line with a nonempty affine section locus on the
generic fibre. After extension to the complex numbers the cube theorem
allows us to form opposite translates. Their common degree gives a
projective embedding whose class is still pulled from the generic fibre.
-/
noncomputable section
open New New.Arakelov New.Variety New.WeakNeron.TorsionPolarization
open CategoryTheory AlgebraicGeometry CommRingCat NumberField
namespace Colmez.Graph
open Vacuum.Refinement
variable {L : Type} [Field L] {σ : L →+* ℂ}
    {A : Over (Spec (of L))} [IsAbelianScheme A]
    {X : Over (Spec (of ℂ))} [IsAbelianScheme X]
    {p : (Over.map (specMap σ)).obj X ⟶ A}

set_option maxHeartbeats 1500000 in
theorem projective_class (h : IsGroupBaseChange (R := ℤ) (specMap σ) p) :
    ∃ (J : Type) (_ : Finite J) (N : LineBundle X.left J),
      N.IsProjEmbedding X.hom ∧ N.picClass.ParallelogramLaw ∧
      ∃ c : Pic A.left, N.picClass = c.pull p.left := by
  let : A.left.Over (Spec (of L)) := ⟨A.hom⟩
  let : X.left.Over (Spec (of ℂ)) := ⟨X.hom⟩
  obtain ⟨D,s,U,hD,ha,hn,hs,_⟩ := exists_symmetric_affine_section A
  let q : X.left ⟶ A.left := p.left
  let M : LineBundle X.left (A.left × A.left) := D.pull q
  let t : M.H0 ℂ := ⟨fun i => (s.val i).pull p.left,s.property.1.pull p.left,
    fun i T y hy => s.property.2 i T (y ≫ p.left) (fun e => hy (landsIn_preimage.mpr e))⟩
  have ht : NonvanishingOn M t.val (q ⁻¹ᵁ U) := by
    intro i T y hy
    exact landsIn_preimage.trans (hs i T (y ≫ p.left) (landsIn_preimage.mp hy))
  have : IsAffineHom q := MorphismProperty.of_isPullback h.isPullback.flip inferInstance
  have surj : Surjective (specMap σ) :=
    ⟨fun _ => ⟨IsLocalRing.closedPoint ℂ,Subsingleton.elim _ _⟩⟩
  have : Surjective q := MorphismProperty.of_isPullback h.isPullback.flip surj
  have hne : ((q ⁻¹ᵁ U) : Set X.left).Nonempty := by
    obtain ⟨x,hx⟩ := hn
    obtain ⟨y,hy⟩ := q.surjective x
    exact ⟨y,show q y ∈ U by rwa [hy]⟩
  have symm : M.picClass.IsSymmetric := by
    intro T x
    change (D.picClass.pull p.left).atPoint (A := X) (-x) = (D.picClass.pull p.left).atPoint (A := X) x
    rw [h.atPoint_pull,h.atPoint_pull,map_neg,hD]
  have hp := (field_cube_of_constantProjectiveSectionMatrix
    constantProjectiveSectionMatrix ℂ).parallelogramLaw symm
  have : IsIntegral X.left := IsAbelianScheme.isIntegral_over_field X
  obtain ⟨J,hJ,C,hc,hc',ha'⟩ := Projectivity.finite_system (M.pow 2)
    (Projectivity.affine_near_point M t _ hp ht (ha.preimage q) hne)
  obtain ⟨n,hpow⟩ := exists_projective_powers_of_affine_system X C hc ha'
  obtain ⟨K,hK,H,hH,he⟩ := hpow n le_rfl
  refine ⟨K,hK,H,he,?_,(n * 2 : ℕ) • D.picClass,?_⟩
  · rw [hH,hc',LineBundle.picClass_pow,smul_smul]
    intro T x y
    have hr := congrArg ((n * 2 : ℕ) • ·) (hp x y)
    simpa only [Pic.atPoint,map_nsmul,smul_add,smul_comm (n * 2) 2] using hr
  · rw [hH,hc',LineBundle.picClass_pow,smul_smul,map_nsmul]
    rfl

theorem generic_projective_class [NumberField L] (σ : L →+* ℂ)
    (B : Over (Spec (of (𝓞 L)))) [IsAbelianScheme B] :
    ∃ (J : Type) (_ : Finite J) (N : LineBundle (fibre σ B).left J),
      N.IsProjEmbedding (fibre σ B).hom ∧ N.picClass.ParallelogramLaw ∧
      ∃ c : Pic (generic B).left, N.picClass = c.pull (genericProjection σ B).left :=
  projective_class (IsGroupBaseChange.forgetAction _ _ (genericProjection_base σ B))

end Colmez.Graph
