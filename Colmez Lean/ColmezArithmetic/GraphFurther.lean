import ColmezArithmetic.GraphRealization

/-!
# Passing an integral realization to a larger coefficient field

In a tower the two integral projections are compatible on the original
complex fibre. This permits one common extension for a finite family.
-/
noncomputable section
open New New.Arakelov New.ModelDescent CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open CommRingCat NumberField
namespace Colmez.Graph
variable {L K F : Type} [Field L] [NumberField L] [Field K] [NumberField K]
    [Field F] [NumberField F] {A B : Over (Spec (of (𝓞 L)))}
    [IsAbelianScheme A] [IsAbelianScheme B]
    {X Y : Over (Spec (of ℂ))}
    {i : L →+* ℂ} {p : (Over.map (complexBase i)).obj X ⟶ A}
    {q : (Over.map (complexBase i)).obj Y ⟶ B}
    {f : X ⟶ Y} {φ : L →+* K} {σ : K →+* ℂ} {τ : F →+* ℂ} {ψ : L →+* F}

theorem integral_square (κ : K →+* F) (h : κ.comp φ = ψ) :
    intBaseHom κ ≫ intBaseHom φ = intBaseHom ψ := by
  subst ψ
  exact spMap_comp_eq (show (ringHomInt κ).comp (ringHomInt φ) = ringHomInt (κ.comp φ)
    from RingHom.ext fun _ => rfl)

set_option maxHeartbeats 950000 in
theorem tower (κ : K →+* F) (h : κ.comp φ = ψ) (A : Over (Spec (of (𝓞 L))))
    [IsAbelianScheme A] :
    ∃ a : (Over.map (intBaseHom κ)).obj (integralOver ψ A) ⟶ integralOver φ A,
      IsGroupBaseChange (R := ℤ) (intBaseHom κ) a ∧
      a.left ≫ pullback.fst A.hom (intBaseHom φ) = pullback.fst A.hom (intBaseHom ψ) := by
  exact factor_linear_base_change _ _ (integral_square κ h)
    (Variety.isGroupBaseChange_counit (A := A) (O := ℤ) (intBaseHom ψ))

set_option maxHeartbeats 1500000 in
theorem Realizes.further (h : Realizes p q f φ σ) (κ : K →+* F)
    (hκ : τ.comp κ = σ) (hφ : κ.comp φ = ψ) :
    Realizes p q f ψ τ := by
  obtain ⟨g,a,hg,ha,he⟩ := h
  obtain ⟨u,hu,eu⟩ := tower κ hφ A
  obtain ⟨v,hv,ev⟩ := tower κ hφ B
  obtain ⟨g',hg',eg⟩ := transfer hu hv g
  have hc : complexBase τ ≫ intBaseHom κ = complexBase σ := by
    rw [complexBase_comp_intBaseHom,hκ]
  let y : (Over.map (intBaseHom κ)).obj ((Over.map (complexBase τ)).obj X) ⟶
      integralOver φ A := Over.homMk a.left (by
    rw [Over.w a]
    change X.hom ≫ complexBase σ = (X.hom ≫ complexBase τ) ≫ intBaseHom κ
    rw [Category.assoc,hc])
  let z := hu.pointEquiv.symm y
  have hz : z.left ≫ u.left = a.left :=
    congrArg Over.Hom.left (hu.pointEquiv.apply_symm_apply y)
  refine ⟨g',z,hg',?_,?_⟩
  · rw [← eu,← Category.assoc,hz,ha]
  · rw [← ev,← Category.assoc g'.left,eg,Category.assoc u.left,← Category.assoc z.left,hz,he]

end Colmez.Graph
