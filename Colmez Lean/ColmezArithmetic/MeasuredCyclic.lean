import ColmezArithmetic.MeasuredReduction

/-!
# Local generators on the integral cotangent lattice

Specialize the Hodge inclusion and lift a generator of the resulting
cotangent representation. This gives local generators of the dual of
the Lie lattice itself.
-/
noncomputable section
open NumberField New.Colmez SharedLean.CM Module
open scoped Classical
namespace Colmez.Measured
attribute [local instance] Ideal.Quotient.field
variable {E L ι : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    {M : Submodule (𝓞 L) (ι → L)} {e : ι → E →ₐ[ℚ] L}
    (hs : StableLie e M)

def cotangentAction (a : 𝓞 E) : End (𝓞 L) (Dual (𝓞 L) M) :=
  (latticeAction (fun i => integralLabel (e i)) M hs a).dualMap

set_option synthInstance.maxHeartbeats 180000 in
set_option maxHeartbeats 1400000 in
theorem local_cotangent (hfg : M.FG) (hH : IntegralHodge e M hs)
    (P : Ideal (𝓞 L)) (hp : P.IsMaximal) :
    ∃ (ξ : Dual (𝓞 L) M) (s : 𝓞 L), s ∉ P ∧
      ∀ ζ, s • ζ ∈ Submodule.span (𝓞 L) (Set.range fun a => cotangentAction hs a ξ) := by
  have : Module.Finite (𝓞 L) M := Module.Finite.iff_fg.mpr hfg
  have : Module.FinitePresentation (𝓞 L) M := Module.finitePresentation_of_finite _ _
  have : Module.Projective (𝓞 L) M := Module.Flat.projective_of_finitePresentation
  have hj := quotient_baseChange (M := M) P
  have hd := projective_dual_baseChange hj
  obtain ⟨u,hu⟩ := cotangent_of_hodge e M hs hfg (hodgeFibers_of_integral e M hs hfg hH) P hp
  let T := fun a => quotAction (fun i => integralLabel (e i)) M hs P a
  refine lift_generator hp hd (cotangentAction hs) (fun a => (T a).dualMap) ?_ u hu
  intro a ξ
  exact dual_intertwines hj (latticeAction (fun i => integralLabel (e i)) M hs a)
    (T a) (fun _ => rfl) ξ

end Colmez.Measured
