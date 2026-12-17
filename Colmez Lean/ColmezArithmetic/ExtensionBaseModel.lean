import ColmezArithmetic.ExtensionBaseExponential
import ColmezArithmetic.ExtensionBaseHodge
import ColmezArithmetic.ExtensionBaseHeight
import ColmezArithmetic.ExtensionHeight

/-!
# Construction of an eigenmodel after extending the isogeny field

The original primitive charts and integral Hodge data lie over the small
field. Only the diagonal homomorphisms of complex tori must extend to
morphisms over the larger ring of integers. The resulting eigenmodel
has the Faltings height of the original scheme.
-/
noncomputable section
open New New.Arakelov New.Variety CategoryTheory AlgebraicGeometry CommRingCat NumberField
  SharedLean.CM
open scoped Classical
namespace Colmez
variable {E K L T : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Field L] [NumberField L] [Field T] [NumberField T]

section
variable {n : ℕ} (X : HodgeChart L n) [ModuleObj (𝓞 E) X.A]
  {e : Fin n → E →ₐ[ℚ] L}

set_option maxHeartbeats 750000 in
theorem HodgeChart.extend_eigenchart (φ : L →+* T)
    (hz : IsLieChart X.A (genericBase L) X.V X.z
      (fun a : 𝓞 E => Matrix.diagonal fun i => e i a)) :
    letI := φ.toAlgebra
    letI : ModuleObj (𝓞 E) (X.extend T).A :=
      (inferInstance : ModuleObj (𝓞 E) ((Over.pullback (intBase L T)).obj X.A))
    IsLieChart (X.extend T).A (genericBase T) (X.extend T).V (X.extend T).z
      (fun a : 𝓞 E => Matrix.diagonal fun i => φ (e i a)) := by
  let : Algebra L T := φ.toAlgebra
  have h := isGroupBaseChange_counit (O := 𝓞 E) (A := X.A) (intBase L T)
  have he : (fun a : 𝓞 E => (Matrix.diagonal fun i => e i a).map (ofHom (algebraMap L T))) =
      (fun a : 𝓞 E => Matrix.diagonal fun i => φ (e i a)) :=
    funext fun _ => Matrix.diagonal_map (map_zero (algebraMap L T))
  have hh := isLieChart_pullChart h hz
  rw [he] at hh
  exact hh

end

variable (η : K →ₐ[ℚ] ℂ) (Φ : EmbeddingType E) (ρ : E →ₐ[ℚ] K) (ψ : K →ₐ[ℚ] L)
    {A B : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [IsAbelianScheme B]
    [α : ModuleObj (𝓞 E) A] [β : ModuleObj (𝓞 E) B]

include ρ in
set_option synthInstance.maxHeartbeats 240000 in
set_option maxHeartbeats 3600000 in
theorem EigenModel.of_extensions_after_baseChange [IsCMField E] [IsGalois ℚ K]
    (sm : SmoothOfRelativeDimension (typeDimension η Φ) A.hom)
    (sm' : SmoothOfRelativeDimension (typeDimension η Φ) B.hom)
    (C : PrimitiveEigen A (fun i => ψ.comp (typeLabel η Φ i)))
    (D : PrimitiveEigen B (fun i => ψ.comp (typeLabel η Φ i)))
    (Λ : (L →+* ℂ) → Submodule ℤ (Fin (typeDimension η Φ) → ℂ))
    (U : ∀ σ, CMExponential A (fun i => ψ.comp (typeLabel η Φ i)) σ (Λ σ))
    (V : ∀ σ, CMExponential B (fun i => ψ.comp (typeLabel η Φ i)) σ
      ((ERH.Colmez.hodgePeriodPairing _).dualSubmodule (Λ σ)))
    (φ : L →+* T) (σ' : T →+* ℂ)
    (h : ((U (σ'.comp φ)).baseChange φ σ').ExtendDiagonal ((V (σ'.comp φ)).baseChange φ σ'))
    (k : ((V (σ'.comp φ)).baseChange φ σ').ExtendDiagonal ((U (σ'.comp φ)).baseChange φ σ'))
    (line : DeRhamLine _ (lieLattice A C.z) C.stable)
    (line' : DeRhamLine _ (lieLattice B D.z) D.stable) :
    ∃ X : EigenModel η Φ, X.C.height = faltingsHeight A := by
  let : Algebra L T := φ.toAlgebra
  have hi := label_comp_injective (typeLabel_injective η Φ) ψ
  let X := C.hodge sm hi U
  let Y := D.hodge sm' hi V
  have hp : X.Paired Y := C.paired D sm sm' hi U V
  let h₁ : ModuleObj (𝓞 E) X.A := α
  let h₂ : ModuleObj (𝓞 E) Y.A := β
  let h₁' : ModuleObj (𝓞 E) (X.extend T).A :=
    (inferInstance : ModuleObj (𝓞 E) ((Over.pullback (intBase L T)).obj A))
  let h₂' : ModuleObj (𝓞 E) (Y.extend T).A :=
    (inferInstance : ModuleObj (𝓞 E) ((Over.pullback (intBase L T)).obj B))
  obtain ⟨u⟩ := ((U (σ'.comp φ)).baseChange φ σ').has_isogeny
    ((V (σ'.comp φ)).baseChange φ σ') (typeDimension_eq η Φ ρ) h k
  obtain ⟨v,hv,hv'⟩ := IntegralIsogeny.in_chart (C := X.extend T) (D := Y.extend T) u
    (X.extend_eigenchart φ C.chart) (Y.extend_eigenchart φ D.chart)
    (label_comp_injective hi φ.toRatAlgHom)
  have hX : IntegralHodge _ X.lattice C.stable := integral_of_line _ _ C.stable line
  have hY : IntegralHodge _ Y.lattice D.stable := integral_of_line _ _ D.stable line'
  have hf := frame_of_integral _ _ C.stable X.fg hX C.primitive
  exact ⟨{ L := T, φ := φ.toRatAlgHom.comp ψ, splits := ρ,
           C := X.extend T, D := Y.extend T, pair := X.extend_paired T hp,
           isogeny := v, eigen := hv, eigen' := hv',
           primitive := fun i => X.extend_primitive T (C.primitive i),
           primitive' := fun i => Y.extend_primitive T (D.primitive i),
           hodge := X.extend_hodge φ.toRatAlgHom rfl hX (v.stable hv),
           hodge' := Y.extend_hodge φ.toRatAlgHom rfl hY (v.stable' hv') },
    X.extend_height_of_paired φ.toRatAlgHom rfl (typeLabel_injective η Φ) hp hf⟩

end Colmez
