import ColmezArithmetic.SeparationVacuumDegree
import ColmezArithmetic.SeparationVacuumDescent

/-!
# Similitude and division pullbacks imply transport of the analytic germs

The input compares the rigidified change of frame under integral
similitudes and gives the algebraic local section on the pullback
by [2N]. The frame need not be supplied over a number field. Its
descent and its comparison in the conjugate type are consequences.
-/

noncomputable section
open New New.Space NumberField MvPowerSeries CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum
abbrev algebraics : Subfield ℂ := (algebraicClosure ℚ ℂ).toSubfield

variable {E : Type} [Field E] [CMType E] [WeilData E]

omit [WeilData E] in
theorem Similitude.algebraic (A : Similitude E) (w : InfinitePlace E) :
    A.eigen w ∈ algebraics := by
  apply mem_algebraicClosure_iff.mpr
  exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (A.a : E)).algHom (Φ w).toRatAlgHom

abbrev Series (E : Type) [Field E] [CMType E] := MvPowerSeries (InfinitePlace E) ℂ

/-- The two rigidified comparison laws in the same indexing of the
tangent directions. The coefficients of the *comparison* are algebraic. -/
structure FrameLaw (ρ : ℂ ≃+* ℂ) (F G : Series E) : Prop where
  source : F.constantCoeff = 1
  target : G.constantCoeff = 1
  similarity : ∀ (a : 𝓞 E) (m : ℕ), (a : E) * star (a : E) = (m : E) → 1 < m →
    ∃ U : Series E, U.constantCoeff = 1 ∧ DefinedOver algebraics U ∧
      rescale (fun w => Φ w (a : E)) F = U * F ^ m ∧
      rescale (fun w => ρ (Φ w (a : E))) G = U.map (ρ : ℂ →+* ℂ) * G ^ m

theorem FrameLaw.descend {ρ : ℂ ≃+* ℂ} {F G : Series E} (h : FrameLaw ρ F G) :
    DefinedOver algebraics F ∧ F.map (ρ : ℂ →+* ℂ) = G := by
  obtain ⟨A⟩ := similitude (E := E)
  obtain ⟨U,hu,hU,ef,eg⟩ := h.similarity A.a (A.b ^ 2) A.norm (one_lt_pow₀ A.large (by decide))
  exact ⟨frame_descent A.separating A.algebraic h.source hu hU ef,
    A.transport (ρ : ℂ →+* ℂ) h.source h.target hu ef eg⟩

namespace IntegralSection.Chart
variable {L : Type} [Field L] {X : Over (Spec (of (𝓞 L)))} [AddObj X] {H : IntegralSection X}
    {σ : L →+* ℂ} (C : H.Chart σ E) (ρ : ℂ ≃+* ℂ) [WeilData (Fibre E ρ)]
    (C' : H.Chart ((ρ : ℂ →+* ℂ).comp σ) (Fibre E ρ))
    (s t : InfinitePlace E → ℂ)

/-- On the pullback, P is the regular section in a local algebraic
basis after the normalized translation. The exponent is the square
of the multiplication factor and F and G are the original frames. -/
def DivisionLaw : Prop :=
  ∃ F G : Series E, FrameLaw ρ F G ∧
    ∀ N : ℕ, N ≠ 0 → ∀ u : Unit → E, N • u ∈ idealLattice E Unit →
      ∃ (u' : Unit → Fibre E ρ) (P : Series E),
        Approximates (E := Fibre E ρ) (finiteImage (E := E) u) N u' ∧ DefinedOver algebraics P ∧
        (∀ v : InfinitePlace E × Unit → ℂ,
          C.taylor u s ((2 * (N : ℂ)) • v) =
            line (fun w => v (w,())) (P * F ^ ((2 * N) ^ 2))) ∧
        (∀ v : InfinitePlace E × Unit → ℂ,
          C'.taylor u' (t ∘ (places E ρ).symm) (((2 * (N : ℂ)) • v) ∘ Prod.map (places E ρ).symm id) =
            line (fun w => v (w,())) (P.map (ρ : ℂ →+* ℂ) * G ^ ((2 * N) ^ 2)))

theorem rational_of_division (h : C.DivisionLaw ρ C' s t) : C.RationalTransport ρ C' s t := by
  obtain ⟨F,G,hg,h⟩ := h
  have ht := hg.descend.2
  intro N hN u hu
  obtain ⟨u',P,ha,_,hs,hs'⟩ := h N hN u hu
  refine ⟨u',ha,fun v => ?_⟩
  let w := (2 * (N : ℂ))⁻¹ • v
  have hd : 2 * (N : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hN)
  have he : (2 * (N : ℂ)) • w = v := smul_inv_smul₀ hd v
  have he' : (2 * (N : ℂ)) • (ρ ∘ w) = ρ ∘ v := by
    conv_rhs => rw [← he]
    ext i
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_natCast,
      show ρ 2 = 2 by rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one]]
  have hp := hs w
  have hq := hs' (ρ ∘ w)
  rw [he] at hp
  rw [he'] at hq
  rw [hp, hq, ← line_map, map_mul, map_pow, ht]
  rfl

end IntegralSection.Chart
end Colmez.Vacuum
