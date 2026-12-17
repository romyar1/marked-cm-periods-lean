import ColmezArithmetic.ExtensionBaseScalars

/-!
# Simultaneous separating endomorphisms on the dual CM pair

To distinguish two coordinates choose an algebraic integer separating
the corresponding embeddings. On the second abelian scheme use its CM
conjugate. The actions are adjoint and stay diagonal in both fibre charts.
-/
noncomputable section
open New New.Arakelov New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical ComplexConjugate
namespace Colmez.CMExponential
open Vacuum.Refinement
variable {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] {n : ℕ}
    {A B : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [IsAbelianScheme B]
    [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) B]
    {e : Fin n → E →ₐ[ℚ] L} {σ₀ : L →+* ℂ} {Λ Λ' : Submodule ℤ (Fin n → ℂ)}
    (U : CMExponential A e σ₀ Λ) (V : CMExponential B e σ₀ Λ')
    {W : A.left.Opens} {z : Fin n → Γ(A.left,W)}
    {W' : B.left.Opens} {z' : Fin n → Γ(B.left,W')}
    (hz : IsLieChart A (genericBase L) W z (fun a : 𝓞 E => Matrix.diagonal fun i => e i a))
    (hz' : IsLieChart B (genericBase L) W' z' (fun a : 𝓞 E => Matrix.diagonal fun i => e i a))

include hz hz' in
set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 2400000 in
theorem separators [IsCMField E] (hi : Function.Injective e) (σ : L →+* ℂ)
    (i k : Fin n) (hik : i ≠ k) :
    let A₀ := fibre σ₀ A
    let B₀ := fibre σ₀ B
    let D := fibre σ A
    let D' := fibre σ B
    ∃ (α : A ⟶ A) (_ : IsAdditive α) (α' : B ⟶ B) (_ : IsAdditive α')
      (α₀ : A₀ ⟶ A₀) (_ : IsAdditive α₀) (α₀' : B₀ ⟶ B₀) (_ : IsAdditive α₀')
      (β₀ : A₀ ⟶ A₀) (_ : IsAdditive β₀) (m : ℕ) (αD : D ⟶ D)
      (αD' : D' ⟶ D') (τ τ' : Fin n → L) (χ : Fin n → ℂ),
      α₀.left ≫ (projection σ₀ A).left = (projection σ₀ A).left ≫ α.left ∧
      α₀'.left ≫ (projection σ₀ B).left = (projection σ₀ B).left ≫ α'.left ∧
      αD.left ≫ (projection σ A).left = (projection σ A).left ≫ α.left ∧
      αD'.left ≫ (projection σ B).left = (projection σ B).left ≫ α'.left ∧
      m ≠ 0 ∧ α₀ ≫ β₀ = m • 𝟙 A₀ ∧
      HasTangentMatrix z z α (Matrix.diagonal τ) ∧
      HasTangentMatrix z' z' α' (Matrix.diagonal τ') ∧
      (∀ x : Fin n → ℂ, U.uniform.expMap (fun j => χ j * x j) = U.uniform.expMap x ≫ α₀) ∧
      (∀ x : Fin n → ℂ, V.uniform.expMap (fun j => conj (χ j) * x j) = V.uniform.expMap x ≫ α₀') ∧
      (∀ j, σ (τ' j) = conj (σ (τ j))) ∧ τ' i ≠ τ' k := by
  intro _ _ _ _
  obtain ⟨a,ha⟩ := labels_separate hi i k hik
  have ha0 : a ≠ 0 := fun h => ha (by simp [h])
  obtain ⟨b,hb⟩ := conjugate_scalar a
  obtain ⟨c,m,hm0,hac⟩ := scalar_inverse (fibre σ₀ A) a ha0
  have he (τ : L →+* ℂ) (j) : τ (e j b) = conj (τ (e j a)) :=
    hb (τ.comp (e j).toRingHom)
  refine ⟨a • 𝟙 A,inferInstance,b • 𝟙 B,inferInstance,
    a • 𝟙 (fibre σ₀ A),inferInstance,b • 𝟙 (fibre σ₀ B),inferInstance,
    c • 𝟙 (fibre σ₀ A),inferInstance,m,a • 𝟙 (fibre σ A),b • 𝟙 (fibre σ B),
    fun j => e j a,fun j => e j b,fun j => σ₀ (e j a),
    (isGroupBaseChange_counit (O := 𝓞 E) (A := A) (complexBase σ₀)).smul_id_comp a,
    (isGroupBaseChange_counit (O := 𝓞 E) (A := B) (complexBase σ₀)).smul_id_comp b,
    (isGroupBaseChange_counit (O := 𝓞 E) (A := A) (complexBase σ)).smul_id_comp a,
    (isGroupBaseChange_counit (O := 𝓞 E) (A := B) (complexBase σ)).smul_id_comp b,hm0,hac,
    HasTangentMatrix.smul_id hz a,HasTangentMatrix.smul_id hz' b,
    U.fibre_scalar a,?_,he σ,?_⟩
  · intro x
    simp_rw [← he σ₀]
    exact V.fibre_scalar b x
  · intro h
    apply ha
    have hh := congrArg σ h
    rw [he,he] at hh
    exact σ.injective ((starRingEnd ℂ).injective hh)

end Colmez.CMExponential
