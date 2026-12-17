import ColmezArithmetic.CanonicalSplitting
import ColmezArithmetic.SingleScheme
import SharedLean.CM.CommonEmbeddings
import Lib.CM.Colmez.FaltingsHeightReindex

/-!
# An intrinsic scheme height

The characters of the CM action on the generic tangent space need only
be distinct and have the prescribed complex images. A change of the
field of definition and a permutation of the tangent coordinates give
the presentation over any chosen Galois splitting field.
-/
noncomputable section
open NumberField SharedLean.CM New New.Arakelov
open scoped Classical
namespace Colmez
variable {E K L : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Field L] [NumberField L] {m n : ℕ} {h : ℝ} {Φ : EmbeddingType E}

/-- A single abelian scheme with the given set of complex Lie characters. -/
def IntrinsicHeight (Φ : EmbeddingType E) (h : ℝ) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (σ : L →ₐ[ℚ] ℂ)
    (n : ℕ) (e : Fin n → E →ₐ[ℚ] L), Function.Injective e ∧
    Set.range (fun i => σ.comp (e i)) = Φ.val ∧ AtType e h

theorem AtType.reindex {e : Fin n → E →ₐ[ℚ] L} (he : AtType e h) (u : Fin m ≃ Fin n) :
    AtType (e ∘ u) h := by
  obtain ⟨X,ha,ha',W,z,σ,hs,hz,hX,rfl⟩ := he
  have hmn : m = n := by simpa using Fintype.card_congr u
  refine ⟨X,ha,ha',W,z ∘ u,σ,hmn.symm ▸ hs,?_,hX,rfl⟩
  simpa only [Matrix.submatrix_diagonal_equiv,Function.comp_def] using hz.reindex u

theorem AtType.of_range_eq {e : Fin n → E →ₐ[ℚ] L} {f : Fin m → E →ₐ[ℚ] L}
    (he : AtType e h) (hi : Function.Injective e) (hj : Function.Injective f)
    (hr : Set.range e = Set.range f) : AtType f h := by
  have h' (i : Fin m) : ∃ j, e j = f i := by
    change f i ∈ Set.range e
    rw [hr]
    exact Set.mem_range_self i
  choose a ha using h'
  have hb : Function.Bijective a := by
    refine ⟨fun i j h => hj ((ha i).symm.trans ((congrArg e h).trans (ha j))), ?_⟩
    intro j
    have ht : e j ∈ Set.range f := hr ▸ Set.mem_range_self j
    obtain ⟨i,hi'⟩ := ht
    exact ⟨i,hi ((ha i).trans hi')⟩
  rw [← show e ∘ Equiv.ofBijective a hb = f from funext ha]
  exact he.reindex _

set_option maxHeartbeats 1300000 in
theorem UniformHeight.atType {e : Fin n → E →ₐ[ℚ] L} (he : UniformHeight e h)
    (hi : Function.Injective e) : AtType e h := by
  obtain ⟨X,ha,ha',Λ,hU,hX,rfl⟩ := he
  let σ : L →+* ℂ := Classical.choice inferInstance
  obtain ⟨U⟩ := hU σ
  obtain ⟨W,z,hz⟩ := diagonal_chart U.dimension hi U.complexType
  exact ⟨X,ha,ha',W,z,σ,U.dimension,hz,hX σ,rfl⟩

variable [IsGalois ℚ K]

theorem typeLabel_complex_range (ρ : E →ₐ[ℚ] K) (ι : K →ₐ[ℚ] ℂ) (Φ : EmbeddingType E) :
    Set.range (fun i => ι.comp (typeLabel ι Φ i)) = Φ.val := by
  obtain ⟨f,hf⟩ := closure_factor ρ ι
  ext τ
  constructor
  · rintro ⟨i,rfl⟩
    change typeLabel ι Φ i ∈ splitType ι Φ
    rw [← typeLabel_range]
    exact Set.mem_range_self _
  · intro hτ
    have hc : ι.comp (f.comp (splitMark τ)) = τ := by
      change (ι.comp f).comp (splitMark τ) = _
      rw [hf]
      rfl
    have ht : f.comp (splitMark τ) ∈ Set.range (typeLabel ι Φ) := by
      rw [typeLabel_range]
      change ι.comp (f.comp (splitMark τ)) ∈ Φ.val
      rwa [hc]
    obtain ⟨i,hi⟩ := ht
    exact ⟨i,(congrArg (fun t => ι.comp t) hi).trans hc⟩

theorem SchemeHeight.intrinsic {ι : K →ₐ[ℚ] ℂ} (hs : SchemeHeight ι Φ h) :
    IntrinsicHeight Φ h := by
  obtain ⟨ρ,F,hF,hN,ψ,hψ⟩ := hs
  obtain ⟨σ,hσ⟩ := extend_mark ι ψ
  refine ⟨F,hF,hN,σ,_,_,label_comp_injective (typeLabel_injective ι Φ) ψ,?_,hψ⟩
  change Set.range (fun i => (σ.comp ψ).comp (typeLabel ι Φ i)) = _
  rw [hσ,typeLabel_complex_range ρ]

set_option maxHeartbeats 1200000 in
theorem IntrinsicHeight.scheme (hs : IntrinsicHeight Φ h) (ρ : E →ₐ[ℚ] K)
    (ι : K →ₐ[ℚ] ℂ) : SchemeHeight ι Φ h := by
  obtain ⟨T,hT,hN,σ,r,e,hi,hs,he⟩ := hs
  obtain ⟨F,hF,hc⟩ := (OverFinite.contains σ).and (OverFinite.contains ι)
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hc F le_rfl
  have hu := (he.uniform.extend a).atType (label_comp_injective hi a)
  refine ⟨ρ,F,_,hF,b,hu.of_range_eq (label_comp_injective hi a)
    (label_comp_injective (typeLabel_injective ι Φ) b) ?_⟩
  have hcomp : Function.Injective (fun t : E →ₐ[ℚ] F => F.val.comp t) :=
    fun _ _ ht => AlgHom.ext fun x => F.val.injective (AlgHom.congr_fun ht x)
  apply Set.image_injective.mpr hcomp
  rw [← Set.range_comp,← Set.range_comp]
  change Set.range (fun i => (F.val.comp a).comp (e i)) =
    Set.range (fun i => (F.val.comp b).comp (typeLabel ι Φ i))
  rw [ha,hb,hs,typeLabel_complex_range ρ]

theorem intrinsicHeight_iff_schemeHeight (ρ : E →ₐ[ℚ] K) (ι : K →ₐ[ℚ] ℂ)
    (Φ : EmbeddingType E) (h : ℝ) : IntrinsicHeight Φ h ↔ SchemeHeight ι Φ h :=
  ⟨fun hs => hs.scheme ρ ι,SchemeHeight.intrinsic⟩

theorem intrinsicHeight_iff_canonical (Φ : EmbeddingType E) (h : ℝ) :
    IntrinsicHeight Φ h ↔ SchemeHeight (galoisClosureC E).val Φ h :=
  intrinsicHeight_iff_schemeHeight (splitMark (IsAlgClosed.lift : E →ₐ[ℚ] ℂ)) _ Φ h

end Colmez
