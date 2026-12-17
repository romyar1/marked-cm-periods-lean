import ColmezArithmetic.GoodTerminalRational
import ColmezArithmetic.StageRigidOpen

/-!
# The terminal pullback at every place in the chosen integral origin chart
-/
noncomputable section
open New New.Space New.Variety New.Arakelov NumberField SharedLean.CM CategoryTheory
open AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.ChosenBottom.Stage.PrincipalFrames
open Vacuum Vacuum.IntegralSection Vacuum.Refinement
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    {s : a.Stage x} {M : MarkedSplitting ω j τ s.field}
    {B : CMModel (ω.comp M.ι) (s.field.induce S)} {g : B.Fock}
    [W : WeilData s.L] {σ₀ : B.L →+* ℂ} {h : B.Eigenchart}
    (P : s.PrincipalFrames M B g σ₀ h)

open Local.FrameReading HodgeChart MvPowerSeries
attribute [local instance] Colmez.ChosenBottom.Stage.rayPrime
variable [IsGalois ℚ K] (p : Nat.Primes) (ι : B.L →+* PadicAlgCl p.val)
    {I : Type} [Fintype I] [DecidableEq I] (e : I ≃ InfinitePlace s.L)
    (ξ : ℂ ≃+* ℂ_[p.val])


open Local.Good Local.Ordinary Terminal Scales

set_option maxHeartbeats 650000 in
omit [IsGalois ℚ K] in
theorem smooth_primitive_at (η : ℂ ≃+* PadicAlgCl p.val)
    (hj : W.j = -1 / algebraMap a.F s.L (a.imaginary : a.F))
    (hi : P.IntegralOpen p (η.toRingHom.comp σ₀) P.k)
    (δ : 𝓞 a.F) {n : ℕ} (hn : n ≠ 0)
    (he : algebraMap (𝓞 a.F) (𝓞 s.L) δ * star (algebraMap (𝓞 a.F) (𝓞 s.L) δ) = n)
    {z : 𝔸f s.L} (hz : (fun _ : Unit => z) ∈ localPeriods Unit p.val
      (algebraMap s.L (𝔸f s.L) (algebraMap (𝓞 a.F) (𝓞 s.L) δ : s.L))) :
    s.SmoothSection M B p (η.toRingHom.comp σ₀) (forgetUnit s.L)
      (MvPowerSeries.map (complexToCp η) ((stdSpace s.L Unit).jetSeriesPi
        (fun i => Φ i (star (algebraMap (𝓞 a.F) (𝓞 s.L) δ : s.L)) * s.direction M B g σ₀ i)
        (primitive s.L (P.coefficient σ₀) z))) := by
  let b := algebraMap (𝓞 a.F) (𝓞 s.L) δ
  let V := (stdSpace s.L Unit).jetSeriesPi
    (fun i => Φ i (star (b : s.L)) * s.direction M B g σ₀ i) (primitive s.L (P.coefficient σ₀) z)
  obtain ⟨ξ,hξ,hV⟩ := comparison_germ σ₀ p η V
  have ht := P.smooth_primitive p (η.toRingHom.comp σ₀) ξ hξ hj hi δ hn he hz
  change s.SmoothSection M B p (η.toRingHom.comp σ₀) (forgetUnit s.L)
      (MvPowerSeries.map ξ.toRingHom V) at ht
  rw [hV] at ht
  exact ht

variable (l : s.Levels) [Fact l.N.Prime]

set_option maxHeartbeats 830000 in
omit [IsGalois ℚ K] in
theorem terminalPullback_of_rigid
    (hj : W.j = -1 / algebraMap a.F s.L (a.imaginary : a.F))
    (hP : P.RigidOpen) : s.TerminalPullback l M B g σ₀ (P.coefficient σ₀) := by
  intro η
  let : PadicPlace l.N := ⟨complexToCp η⟩
  intro δ m hm b hn z hz
  have hN : l.N.Prime := Fact.out
  have hm' : m ≠ 0 := fun h => (hN.coprime_iff_not_dvd.mp hm) (h ▸ dvd_zero _)
  have hn' : (l.N*m)^2 ≠ 0 := pow_ne_zero _ (Nat.mul_ne_zero hN.ne_zero hm')
  have he : b * star b = (((l.N*m)^2 : ℕ) : 𝓞 s.L) := by rwa [Nat.cast_pow]
  exact P.smooth_primitive_at (s.terminal l) η hj (hP.integral _ _) δ hn' he hz


end Colmez.ChosenBottom.Stage.PrincipalFrames
