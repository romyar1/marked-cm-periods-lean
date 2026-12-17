import ColmezArithmetic.RectPrime
import ColmezArithmetic.RectHeight
import ColmezArithmetic.StageBaseFrame

/-!
# One field of definition for the row, the column and both adjoints

For a fixed rational prime we descend the four maps together. The field
of definition can vary with the prime, as the normalized coordinate
degrees at the two endpoints do not change.
-/
noncomputable section
open NumberField SharedLean.CM Matrix
open scoped Classical Matrix
namespace Colmez.Rect
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 280000

variable {E B K L : Type} [Field E] [NumberField E] [IsCMField E]
    [Field B] [NumberField B] [IsCMField B] [Algebra E B]
    [Field K] [NumberField K] [IsGalois ℚ K] [Field L] [NumberField L]
    {n m : ℕ} {C C' : HodgeChart L n} {D D' : HodgeChart L m} {σ : L →+* ℂ}
    {P : Frame C σ} {P' : Frame C' σ} {Q : Frame D σ} {Q' : Frame D' σ}
    {α : Fin n → B →ₐ[ℚ] ℂ} {β : Fin m → E →ₐ[ℚ] ℂ}
    {r : Fin n → Fin m} {p : ℕ}
    {f : Matrix (Fin m) (Fin n) ℂ} {u : Matrix (Fin n) (Fin m) ℂ} {γ : B}

theorem prime_of_pair (a : E →ₐ[ℚ] B) (ha : ∀ x, a x = algebraMap E B x)
    (τ : Fin n → B →ₐ[ℚ] K) (hi : Function.Injective τ) (φ : K →ₐ[ℚ] L)
    (hα : ∀ i z, α i z = σ (φ (τ i z))) (ν : Fin m → E →ₐ[ℚ] L)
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
  have hf := P.defined Q (linear f) pair.row
  have hu := Q.defined P (linear u) pair.column
  have hf' := Q'.defined P' (linear fᴴ) (by rw [hdQ,hdP]; exact pair.rowDual)
  have hu' := P'.defined Q' (linear uᴴ) (by rw [hdQ,hdP]; exact pair.columnDual)
  obtain ⟨F,hF,κ,hκ,af,au,af',au'⟩ := (hf.and (hu.and (hf'.and hu'))).with_embedding σ
  subst σ
  let := κ.toAlgebra
  obtain ⟨l⟩ := af.lift κ
  obtain ⟨t⟩ := au.lift κ
  obtain ⟨l'⟩ := af'.lift κ
  obtain ⟨t'⟩ := au'.lift κ
  have ge := prime_of_lifts a ha τ hi (κ.toRatAlgHom.comp φ) hα
    (fun j => κ.toRatAlgHom.comp (ν j)) (C.extend_frame F hC κ.toRatAlgHom rfl)
    (C'.extend_frame F hC' κ.toRatAlgHom rfl) (D.extend_frame F hD κ.toRatAlgHom rfl)
    (D'.extend_frame F hD' κ.toRatAlgHom rfl) hP.extend hQ.extend hr res hp pair l t l' t' i
  rw [HodgeChart.extend_part,HodgeChart.extend_part] at ge
  exact ge

end Colmez.Rect
