import ColmezArithmetic.GraphIntegral
import ColmezArithmetic.GraphRestrict
import SharedLean.CM.CommonField

/-!
# One field for every integral diagonal map

An integral basis of the lattice of admissible maps is finite.
Choose a simultaneous field for those maps and use addition and
integer multiples on the abelian schemes to recover the whole lattice.
-/
noncomputable section
open New New.Arakelov New.Variety CategoryTheory AlgebraicGeometry CommRingCat
open NumberField SharedLean.CM
open scoped Classical
namespace Colmez.CMExponential
open Colmez.Graph Vacuum.Refinement
variable {n : ℕ} {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    {e : Fin n → E →ₐ[ℚ] L} {σ : L →+* ℂ} {Λ Λ' : Submodule ℤ (Fin n → ℂ)}
    {A B : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [IsAbelianScheme B]
    [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) B]
    (U : CMExponential A e σ Λ) (V : CMExponential B e σ Λ')

def DefinedOver (d : diagonalMaps Λ Λ') (F : IntermediateField ℚ ℂ) [NumberField F] : Prop :=
  ∀ φ : L →+* F, F.val.toRingHom.comp φ = σ →
    ∃ f : fibre σ A ⟶ fibre σ B, (∀ z, U.fibreMap z ≫ f = V.fibreMap (d.val * z)) ∧
      Realizes (A := A) (B := B) (projection σ A) (projection σ B) f φ F.val.toRingHom

set_option maxHeartbeats 1700000 in
theorem defined_over (hA : Projective (fibre σ A)) (hB : Projective (fibre σ B))
    (d : diagonalMaps Λ Λ') : OverFinite (U.DefinedOver V d) := by
  obtain ⟨f,hf,he⟩ := U.algebraic V hA hB d
  have hp := isGroupBaseChange_counit (O := 𝓞 E) (A := A) (complexBase σ)
  have hq := isGroupBaseChange_counit (O := 𝓞 E) (A := B) (complexBase σ)
  obtain ⟨F,hF,h⟩ := Colmez.Graph.integral (A := A) (B := B) U.uniform V.uniform
    (IsGroupBaseChange.forgetAction _ _ hp) (IsGroupBaseChange.forgetAction _ _ hq) f
  exact ⟨F,hF,fun K _ hl φ hφ => ⟨f,he,h K hl φ hφ⟩⟩

def BasisOver (F : IntermediateField ℚ ℂ) [NumberField F] : Prop :=
  ∃ D : Module.Basis (Fin (Module.finrank ℚ E)) ℤ (diagonalMaps Λ Λ'), ∀ i, U.DefinedOver V (D i) F

set_option maxHeartbeats 1300000 in
theorem basis_over (hd : 2 * n = Module.finrank ℚ E)
    (hA : Projective (fibre σ A)) (hB : Projective (fibre σ B)) :
    OverFinite (U.BasisOver V) := by
  obtain ⟨D,_⟩ := U.finite_extensions V hd
  obtain ⟨F,hF,h⟩ := OverFinite.all (R := fun i => U.DefinedOver V (D i))
    (fun i => U.defined_over V hA hB (D i))
  exact ⟨F,hF,fun K _ hk => ⟨D,h K hk⟩⟩

section
variable {F : IntermediateField ℚ ℂ} [NumberField F] (φ : L →+* F)
    (U' : CMExponential A e (F.val.toRingHom.comp φ) Λ)
    (V' : CMExponential B e (F.val.toRingHom.comp φ) Λ')

set_option maxHeartbeats 1600000 in
theorem BasisOver.extensions (h : U'.BasisOver V' F) :
    (U'.baseChange φ F.val.toRingHom).ExtendDiagonal (V'.baseChange φ F.val.toRingHom) := by
  obtain ⟨D,hD⟩ := h
  apply extends_on_span _ _ D D.span_eq
  intro i
  obtain ⟨f,hf,hr⟩ := hD i φ rfl
  exact extends_of_realization φ F.val.toRingHom U' V' (D i) hf hr

end
end Colmez.CMExponential
