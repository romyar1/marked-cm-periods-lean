import ColmezArithmetic.RectSpread
import ColmezArithmetic.SeparationWeilProjectionBase

/-!
# Comparing charts over unrelated fields of definition

Take the compositum of the two distinguished coefficient fields inside
the complex numbers, retaining the two original period lattices.
-/
noncomputable section
open NumberField SharedLean.CM Matrix
open scoped Classical Matrix
namespace Colmez.Rect
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 280000

variable {E B K L L' : Type} [Field E] [NumberField E] [IsCMField E]
    [Field B] [NumberField B] [IsCMField B] [Algebra E B]
    [Field K] [NumberField K] [IsGalois ℚ K] [Field L] [NumberField L] [Field L'] [NumberField L']
    {n m : ℕ} {C C' : HodgeChart L n} {D D' : HodgeChart L' m} {σ : L →+* ℂ} {σ' : L' →+* ℂ}
    {P : Frame C σ} {P' : Frame C' σ} {Q : Frame D σ'} {Q' : Frame D' σ'}
    {α : Fin n → B →ₐ[ℚ] ℂ} {β : Fin m → E →ₐ[ℚ] ℂ}
    {r : Fin n → Fin m} {p : ℕ}
    {f : Matrix (Fin m) (Fin n) ℂ} {u : Matrix (Fin n) (Fin m) ℂ} {γ : B}

theorem prime_of_frames (a : E →ₐ[ℚ] B) (ha : ∀ x, a x = algebraMap E B x)
    (τ : Fin n → B →ₐ[ℚ] K) (hi : Function.Injective τ) (φ : K →ₐ[ℚ] L)
    (hα : ∀ i z, α i z = σ (φ (τ i z))) (ν : Fin m → E →ₐ[ℚ] L')
    (hC : CyclicFrame (fun i => φ.comp (τ i)) C.lattice)
    (hC' : CyclicFrame (fun i => φ.comp (τ i)) C'.lattice)
    (hD : CyclicFrame ν D.lattice) (hD' : CyclicFrame ν D'.lattice)
    (hP : Family P P') (hQ : Family Q Q')
    (hr : Function.Surjective r) (res : ∀ i k, r k = r i → (τ k).comp a = (τ i).comp a)
    (hp : p.Prime) (pair : TraceColumn.Pair α β r P.u.lattice Q.u.lattice p f u γ)
    (hdP : P'.u.lattice = (ERH.Colmez.hodgePeriodPairing _).dualSubmodule P.u.lattice)
    (hdQ : Q'.u.lattice = (ERH.Colmez.hodgePeriodPairing _).dualSubmodule Q.u.lattice)
    (i : Fin n) :
    AtPrime p (2 * (C.part C' i - D.part D' (r i)) - Real.log (rootDiscr B / rootDiscr E)) := by
  obtain ⟨F,hF,ψ,κ,hψ,hκ⟩ := Colmez.common_field σ.toRatAlgHom σ'
  have hs : F.val.toRingHom.comp ψ.toRingHom = σ := RingHom.ext hψ
  have hs' : F.val.toRingHom.comp κ.toRingHom = σ' := RingHom.ext hκ
  subst σ σ'
  let := ψ.toAlgebra
  let := κ.toAlgebra
  have ge := prime_of_pair a ha τ hi (ψ.comp φ) hα
    (fun j => κ.comp (ν j)) (C.extend_frame F hC ψ rfl)
    (C'.extend_frame F hC' ψ rfl) (D.extend_frame F hD κ rfl)
    (D'.extend_frame F hD' κ rfl) hP.extend hQ.extend hr res hp pair hdP hdQ i
  rw [HodgeChart.extend_part,HodgeChart.extend_part] at ge
  exact ge

end Colmez.Rect
