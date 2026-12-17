import ColmezArithmetic.PeriodAlignment
import ColmezArithmetic.Restriction
import SharedLean.CM.DiagonalLattice
import SharedLean.CM.PeriodSplitting

/-!
# Restriction of a CM exponential to a subfield

Retain the actual point map and the large period lattice. The
restriction of the action repeats the smaller labels. A single
integral period with all coordinates nonzero cuts out a summand.
-/
noncomputable section
open New New.Arakelov CategoryTheory AlgebraicGeometry CommRingCat NumberField SharedLean.CM
open scoped Classical
namespace Colmez.CMExponential
variable {E K L : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Field L] [NumberField L] {m n : ℕ}
    {A : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [ModuleObj (𝓞 K) A]
    {e : Fin m → E →ₐ[ℚ] L} {d : Fin n → K →ₐ[ℚ] L} {σ : L →+* ℂ}
    {Λ : Submodule ℤ (Fin n → ℂ)} (U : CMExponential A d σ Λ)
    (ι : E →ₐ[ℚ] K) (r : Fin n → Fin m)

@[instance_reducible] def restrictAction (ι : E →ₐ[ℚ] K) (A : Over (Spec (of (𝓞 L))))
    [AddObj A] [ModuleObj (𝓞 K) A] : ModuleObj (𝓞 E) A where
  homModule T := Module.compHom (T ⟶ A) (integralLabel ι)
  comp_smul a c x := ModuleObj.comp_smul a (integralLabel ι c) x

def restricted (U : CMExponential A d σ Λ) (ι : E →ₐ[ℚ] K) (r : Fin n → Fin m)
    (he : ∀ i, (d i).comp ι = e (r i)) :
    letI := restrictAction ι A
    CMExponential A (e ∘ r) σ Λ :=
  let u := U.u
  have lattice := U.lattice
  have ker := U.ker
  have surj := U.surj
  have hol := U.hol
  have immersion := U.immersion
  have universal := @U.universal
  have action := U.action
  letI := restrictAction ι A
  { u := u
    lattice := lattice
    ker := ker
    surj := surj
    hol := hol
    immersion := immersion
    universal := @universal
    action := by
      intro a z
      have h : (fun i => σ ((e ∘ r) i a)) = fun i => σ (d i (integralLabel ι a)) := by
        funext i
        exact congrArg σ (AlgHom.congr_fun (he i) (a : E)).symm
      rw [h]
      exact action (integralLabel ι a) z }

include U in
theorem restriction_summand (he : ∀ i, (d i).comp ι = e (r i)) (hr : Function.Surjective r)
    (hd : 2 * n = Module.finrank ℚ K) (hm : 2 * m = Module.finrank ℚ E) :
    ∃ Δ : Submodule ℤ (Fin m → ℂ), Nonempty (PeriodSummand r Δ Λ) := by
  let := U.lattice
  obtain ⟨v,hv,_,hne⟩ := U.stable.vector (by rw [Fintype.card_fin,hd])
  let τ := fun i => σ.toRatAlgHom.comp (e i)
  let W := U.restricted ι r he
  let := restrictAction ι A
  exact exists_period_summand τ (by rw [Fintype.card_fin,hm]) r hr
    W.stable hv hne

end Colmez.CMExponential
