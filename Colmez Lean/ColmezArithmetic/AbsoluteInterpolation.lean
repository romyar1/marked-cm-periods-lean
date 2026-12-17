import SharedLean.FiniteInterpolation
import SharedLean.CM.CommonEmbeddings
import ColmezArithmetic.CanonicalSplitting
import ColmezArithmetic.ArtinTheory

/-!
# A single functional on the absolute Galois group

Every finite system of prescribed values is tested in a common normal
field. Every constraint is assumed stable under all normal enlargements
of its own field, with no CM condition on the common enlargement.
-/
noncomputable section
open NumberField SharedLean.CM New
open scoped Classical
namespace Colmez

def StableValue (f : (Qbar ≃ₐ[ℚ] Qbar) → ℂ) (z : ℂ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K) (j : K →ₐ[ℚ] Qbar)
      (u : (K ≃ₐ[ℚ] K) → ℂ), f = pullAlong j u ∧
    ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (φ : K →ₐ[ℚ] L),
      artinZ L 0 (dual (pullAlong φ u)) = z

theorem StableValue.eventual {f : (Qbar ≃ₐ[ℚ] Qbar) → ℂ} {z : ℂ}
    (h : StableValue f z) :
    OverFinite (Ω := Qbar) (fun F _ =>
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
        (ι : L →ₐ[ℚ] Qbar) (e : F →ₐ[ℚ] L), ι.comp e = F.val →
        ∃ v : (L ≃ₐ[ℚ] L) → ℂ, f = pullAlong ι v ∧ artinZ L 0 (dual v) = z) := by
  obtain ⟨K,hK,hN,hG,j,u,rfl,hu⟩ := h
  obtain ⟨F,hF,h⟩ := OverFinite.contains j
  refine ⟨F,hF,?_⟩
  intro T hT ht L _ _ _ ι e he
  obtain ⟨ψ,hψ⟩ := h T ht
  refine ⟨pullAlong (e.comp ψ) u,?_,hu L (e.comp ψ)⟩
  have hj : ι.comp (e.comp ψ) = j := by
    change (ι.comp e).comp ψ = _
    rw [he,hψ]
  funext g
  exact congrArg u ((restrictAlong_comp (e.comp ψ) ι g).trans
    (congrArg (fun k : K →ₐ[ℚ] Qbar => restrictAlong k g) hj)).symm

abbrev StableEntry := {p : ((Qbar ≃ₐ[ℚ] Qbar) → ℂ) × ℂ // StableValue p.1 p.2}

theorem stable_interpolation :
    ∃ P : AbsolutePeriod, ∀ f z, StableValue f z → P f = z := by
  let u := fun i : StableEntry => i.val.1
  let w := fun i : StableEntry => i.val.2
  suffices ∃ P : AbsolutePeriod, ∀ i : StableEntry, P (u i) = w i by
    obtain ⟨P,hP⟩ := this
    exact ⟨P,fun f z h => hP ⟨(f,z),h⟩⟩
  apply SharedLean.interpolate_quotients.{0} u w
  intro s
  obtain ⟨F,hF,h⟩ := OverFinite.all (fun i : ↥s => i.val.property.eventual)
  let L := galoisClosureC F
  let e : F →ₐ[ℚ] L := splitMark (IsAlgClosed.lift : F →ₐ[ℚ] ℂ)
  obtain ⟨ι,hι⟩ := extend_mark F.val e
  refine ⟨(L ≃ₐ[ℚ] L),restrictAlong ι,restrictAlong_surjective ι,(artinZ L 0).comp dual,?_⟩
  intro i hi
  exact h F le_rfl ⟨i,hi⟩ L ι e hι

end Colmez
