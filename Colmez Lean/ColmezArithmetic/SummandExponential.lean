import ColmezArithmetic.DiagonalPeriods

/-!
# Restricting a CM uniformisation to a split summand

A retraction on the two integral schemes and a retraction of the
period lattices agree on the large exponential. The smaller cover is
obtained by first including the vector and then retracting its image.
Its kernel is the prescribed smaller lattice.
-/
noncomputable section
open New New.Arakelov NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.CMExponential
variable {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] {m n : ℕ}
    {A X : Over (Spec (of (𝓞 L)))} [AddObj A] [AddObj X]
    [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) X]
    {e : Fin m → E →ₐ[ℚ] L} {r : Fin n → Fin m} {σ : L →+* ℂ}
    {Λ : Submodule ℤ (Fin n → ℂ)} {Δ : Submodule ℤ (Fin m → ℂ)}
    (U : CMExponential A (e ∘ r) σ Λ)
    (f : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (g : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ))

set_option synthInstance.maxHeartbeats 220000 in
set_option maxHeartbeats 2300000 in
theorem summand_exponential [IsFullRankLattice Δ]
    (hgf : g.comp f = LinearMap.id)
    (hf : ∀ z ∈ Δ, f z ∈ Λ) (hg : ∀ z ∈ Λ, g z ∈ Δ)
    (hmul : ∀ (d : Fin m → ℂ) z, f (d * z) = (d ∘ r) * f z)
    (ι : X ⟶ A) (ρ : A ⟶ X) [IsLinear (R := 𝓞 E) ι] [IsLinear (R := 𝓞 E) ρ]
    (hi : ι ≫ ρ = 𝟙 X) (hε : ∀ z, U.u z ≫ (ρ ≫ ι) = U.u (f (g z))) :
    ∃ V : CMExponential X e σ Δ, (∀ z, V.u z = U.u (f z) ≫ ρ) ∧
      (∀ z, V.u z ≫ ι = U.u (f z)) ∧ ∀ z, V.u (g z) = U.u z ≫ ρ := by
  let F := f.toContinuousLinearMap
  let G := g.toContinuousLinearMap
  let v := (IsAddMonHom.addMonoidHom ρ _).comp (U.u.comp f.toAddMonoidHom)
  have gf (z : Fin m → ℂ) : g (f z) = z := LinearMap.congr_fun hgf z
  have hv (z : Fin m → ℂ) : v z ≫ ι = U.u (f z) := by
    change (U.u (f z) ≫ ρ) ≫ ι = _
    rw [Category.assoc,hε,gf]
  have hp (z : Fin n → ℂ) : v (g z) = U.u z ≫ ρ := by
    change U.u (f (g z)) ≫ ρ = _
    rw [← hε,Category.assoc,Category.assoc,hi,Category.comp_id]
  have hol (z : Fin m → ℂ) : HolomorphicAt (fun x => (v x).left) z :=
    ((U.hol (F z)).comp (F.analyticAt z)).comp_hom ρ.left
  refine ⟨⟨v,?_,?_,hol,⟨hol 0,?_⟩,?_,?_⟩,fun _ => rfl,hv,hp⟩
  · intro z
    constructor
    · intro hz
      have hz' : f z ∈ Λ := (U.ker _).mp (by rw [← hv,hz,AddMonObj.zero_comp])
      exact gf z ▸ hg (f z) hz'
    · intro hz
      change U.u (f z) ≫ ρ = 0
      rw [(U.ker _).mpr (hf z hz),AddMonObj.zero_comp]
  · intro x
    obtain ⟨z,hz⟩ := U.surj (x ≫ ι)
    exact ⟨g z,by rw [hp,hz,Category.assoc,hi,Category.comp_id]⟩
  · intro z hz
    have hz' : IsFirstOrderConst (fun x => (U.u (f x)).left) 0 z := by
      have h : IsFirstOrderConst (fun x => (v x ≫ ι).left) 0 z := hz.comp_hom ι.left
      simpa only [hv] using h
    have h : IsFirstOrderConst (fun x => (U.u x).left) (F 0) (F z) :=
      (isJet_comp_iff F.hasFDerivAt (U.hol _)).mp hz'
    rw [map_zero] at h
    have h0 : f z = 0 := U.immersion.2 _ h
    rw [← gf z,h0,map_zero]
  · intro W _ γ hγ
    let γ' := (IsAddMonHom.addMonoidHom ι _).comp γ
    have hh : HolomorphicAt (fun x => (γ' x).left) 0 := hγ.comp_hom ι.left
    obtain ⟨T,hT⟩ := U.universal γ' hh
    refine ⟨G.comp T,fun z => ?_⟩
    change v (g (T z)) = γ z
    rw [hp,hT]
    change (γ z ≫ ι) ≫ ρ = _
    rw [Category.assoc,hi,Category.comp_id]
  · intro a z
    let d := fun i => σ (e i a)
    have hd : f ((Matrix.diagonal d).mulVec z) =
        (Matrix.diagonal (d ∘ r)).mulVec (f z) := by
      rw [show (Matrix.diagonal d).mulVec z = d * z from
        funext fun i => Matrix.mulVec_diagonal _ _ _,hmul]
      exact funext fun i => (Matrix.mulVec_diagonal _ _ _).symm
    change U.u (f ((Matrix.diagonal d).mulVec z)) ≫ ρ = a • (U.u (f z) ≫ ρ)
    rw [hd,show U.u ((Matrix.diagonal (d ∘ r)).mulVec (f z)) = a • U.u (f z) from
      U.action a (f z),IsLinear.smul_comp]

end Colmez.CMExponential
