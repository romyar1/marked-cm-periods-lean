import ColmezArithmetic.SingleIsogeny

/-!
# Comparing heights after a common finite extension

The two arbitrary period lattices are kept separate. The maps supplied
by projectivity are transported to the field of primitive eigencharts.
The equality of the two original heights follows by base change.
-/
noncomputable section
open New New.Arakelov New.Variety NumberField SharedLean.CM CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez
open Vacuum.Refinement
variable {E K L : Type} [Field E] [NumberField E] [Field K] [NumberField K] [Field L] [NumberField L]
    {n : ℕ} {A B : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [IsAbelianScheme B]
    [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) B]
    {e : Fin n → E →ₐ[ℚ] L} {σ₀ : L →+* ℂ}

namespace CMExponential
section
variable {F : IntermediateField ℚ ℂ} [NumberField F]
    {X Y : Over (Spec (of (𝓞 F)))} [IsAbelianScheme X] [IsAbelianScheme Y]
    [ModuleObj (𝓞 E) X] [ModuleObj (𝓞 E) Y]
    {a : Fin n → E →ₐ[ℚ] F} {Λ Λ' : (F →+* ℂ) → Submodule ℤ (Fin n → ℂ)}
    (U : ∀ σ, CMExponential X a σ (Λ σ)) (V : ∀ σ, CMExponential Y a σ (Λ' σ))

set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 2900000 in
theorem equal_height_of_maps (hi : Function.Injective a) (hd : 2 * n = Module.finrank ℚ E)
    (h : (U F.val.toRingHom).ExtendDiagonal (V F.val.toRingHom))
    (k : (V F.val.toRingHom).ExtendDiagonal (U F.val.toRingHom)) :
    faltingsHeight X = faltingsHeight Y := by
  have sm := (U F.val.toRingHom).dimension
  have sm' := (V F.val.toRingHom).dimension
  obtain ⟨T,_,hFT,⟨C⟩,⟨D⟩⟩ := charts (U F.val.toRingHom) (V F.val.toRingHom) sm sm' hi
  let φ := IntermediateField.inclusion hFT
  let := φ.toAlgebra
  let f := φ.toRingHom
  let σ := T.val.toRingHom
  rw [← height_pullback U sm (T := T),← height_pullback V sm' (T := T)]
  exact equal_height_in_charts
    (A := (Over.pullback (intBase F T)).obj X) (B := (Over.pullback (intBase F T)).obj Y)
    (e := fun i => φ.comp (a i)) (σ₀ := σ)
    (Λ := fun τ => Λ (τ.comp f)) (Λ' := fun τ => Λ' (τ.comp f))
    (fun τ => (U (τ.comp f)).baseChange f τ) (fun τ => (V (τ.comp f)).baseChange f τ)
    (label_comp_injective hi φ) hd C D
    (baseChange_diagonal f σ _ _ h) (baseChange_diagonal f σ _ _ k)
end

variable {Λ Λ' : (L →+* ℂ) → Submodule ℤ (Fin n → ℂ)}
    (U : ∀ σ, CMExponential A e σ (Λ σ)) (V : ∀ σ, CMExponential B e σ (Λ' σ))

include U V in
set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 2800000 in
theorem equal_height (hi : Function.Injective e) (hd : 2 * n = Module.finrank ℚ E)
    (hA : Projective (fibre σ₀ A)) (hB : Projective (fibre σ₀ B)) :
    faltingsHeight A = faltingsHeight B := by
  obtain ⟨F,_,φ,_,h,k⟩ := common_extensions U V hd σ₀ hA hB
  let := φ.toAlgebra
  rw [← height_pullback U (U σ₀).dimension (T := F),← height_pullback V (V σ₀).dimension (T := F)]
  exact equal_height_of_maps
    (X := (Over.pullback (intBase L F)).obj A) (Y := (Over.pullback (intBase L F)).obj B)
    (a := fun i => φ.toRatAlgHom.comp (e i))
    (Λ := fun τ => Λ (τ.comp φ)) (Λ' := fun τ => Λ' (τ.comp φ))
    (fun τ => (U (τ.comp φ)).baseChange φ τ) (fun τ => (V (τ.comp φ)).baseChange φ τ)
    (label_comp_injective hi φ.toRatAlgHom) hd h k

end CMExponential
end Colmez
